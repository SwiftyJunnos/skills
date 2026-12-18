# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""OCaml plug-in for tools/langdriver.py. JSON tags distinguish tuple/option/unit."""
import hashlib
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
HERE=Path(__file__).resolve().parent
FE=HERE.parents[1]/'Frontend'
sys.path.insert(0,str(FE))
import ocamltool
spec=importlib.util.spec_from_file_location('ocaml_oracle',HERE/'oracle.py')
oracle=importlib.util.module_from_spec(spec); spec.loader.exec_module(oracle)
COMMENT='(*'
EXT='.ml'
ORACLE_NAME='ocamlopt'
FRONTEND='Languages/OCaml/Frontend/ocaml2lhl.py'
UNIT_TARGETS=['OCamlTests','Harness.OCaml']
BUILD_TARGETS=['OCaml','Harness.OCaml']
COPY=['Core','Languages','tools','lakefile.toml','lake-manifest.json','lean-toolchain']
MUTANT_LEAN_TIMEOUT=60
GEN_DEV=[]

def hashes(paths): return [(p.name,hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths]
def frontend_identity(frontend):
    fe=Path(frontend).resolve().parent
    return hashes(sorted(fe.glob('*.py'))+sorted(fe.glob('*.ml'))+sorted(fe.glob('*.json'))+[fe.parent/'oracle.toml'])+[ocamltool.version(),sorted(ocamltool.env().items())]
def oracle_identity():
    return hashes([HERE/'oracle.py',FE/'dump.ml',FE/'ocamltool.py',ocamltool.PIN_FILE])+[ocamltool.version(),sorted(ocamltool.env().items())]
SLICE=re.compile(r'^\(\* lhl-slice: ([A-Za-z0-9_,]+)\n\*\)$',re.M)
# `(* lhl-extended` + `*)`: translate with the extended slice (ocaml2lhl.py --extended).
EXTENDED=re.compile(r'^\(\* lhl-extended\n\*\)$',re.M)
# `(* lhl-closures` + `*)` (with lhl-extended): --closures. `(* lhl-depth: N` + `*)`: the
# program's call-depth bound (--depth-limit N; the oracle counts to the same N).
CLOSURES=re.compile(r'^\(\* lhl-closures\n\*\)$',re.M)
DEPTH_MARK=re.compile(r'^\(\* lhl-depth: ([0-9]+)\n\*\)$',re.M)
# `(* lhl-hidden-arg: F:G1:G2` + `*)` (with lhl-extended): --hidden-arg F:G1:G2 (Base's int_math.ml).
# `(* lhl-adt` + `*)` (with lhl-extended): --adt, algebraic data types (Base's map.ml).
ADT=re.compile(r'^\(\* lhl-adt\n\*\)$',re.M)
# `(* lhl-heap` + `*)` (with lhl-extended, lhl-closures, lhl-adt): --heap (Core's Doubly_linked and Union_find).
HEAP=re.compile(r'^\(\* lhl-heap\n\*\)$',re.M)
# `(* lhl-strings` + `*)` (with lhl-heap): --strings (Base's string.ml).
STRINGS=re.compile(r'^\(\* lhl-strings\n\*\)$',re.M)
# `(* lhl-sort` + `*)` (with lhl-strings): --sort (Base's binary_search.ml and array.ml).
SORT=re.compile(r'^\(\* lhl-sort\n\*\)$',re.M)
# `(* lhl-intconv` + `*)` (with lhl-sort): --intconv (Base's int_conversions.ml).
INTCONV=re.compile(r'^\(\* lhl-intconv\n\*\)$',re.M)
HIDDEN_ARG=re.compile(r'^\(\* lhl-hidden-arg: ([A-Za-z0-9_.:]+)\n\*\)$',re.M)
# `(* lhl-lib: opaque1,opaque2` + `*)` (with lhl-slice): translate in library mode
# (--lib-src: the program compiled with -bin-annot-occurrences, identifiers
# resolved by shapes), with these never-returning functions as opaque raises.
LIB=re.compile(r'^\(\* lhl-lib:([A-Za-z0-9_,]*)\n\*\)$',re.M)
def translate(path,frontend):
    # `(* lhl-slice: f,g` + `*)`: translate only the reach set of f and g (--slice);
    # the other items of the program are compiled (and run by the oracle) but not translated.
    m=SLICE.findall(Path(path).read_text())
    if len(m)>1: raise ValueError('several lhl-slice markers')
    extra=['--slice',m[0]] if m else []
    if EXTENDED.search(Path(path).read_text()): extra.append('--extended')
    if CLOSURES.search(Path(path).read_text()): extra.append('--closures')
    if ADT.search(Path(path).read_text()): extra.append('--adt')
    if HEAP.search(Path(path).read_text()): extra.append('--heap')
    if STRINGS.search(Path(path).read_text()): extra.append('--strings')
    if SORT.search(Path(path).read_text()): extra.append('--sort')
    if INTCONV.search(Path(path).read_text()): extra.append('--intconv')
    dm=DEPTH_MARK.findall(Path(path).read_text())
    if len(dm)>1: raise ValueError('several lhl-depth markers')
    if dm: extra+=['--depth-limit',dm[0]]
    for h in HIDDEN_ARG.findall(Path(path).read_text()): extra+=['--hidden-arg',h]
    lib=LIB.findall(Path(path).read_text())
    if len(lib)>1: raise ValueError('several lhl-lib markers')
    src=['--src',path]
    if lib:
        # library mode does not combine with the extended slice (the frontend rejects it)
        src=['--lib-src',path]
        for o in filter(None,lib[0].split(',')): extra+=['--opaque-raise',o]
    r=subprocess.run([sys.executable,frontend,*src,'--module','T',*extra],capture_output=True,text=True,timeout=180)
    return dict(rc=r.returncode,stdout=r.stdout,stderr=r.stderr)
def lean_val(v):
    if isinstance(v,bool): return '(.bool '+str(v).lower()+')'
    if isinstance(v,int) and -(2**62)<=v<2**62: return f'(.int ({v}))'
    if v is None: return '.none'
    if isinstance(v,list): return '(.list ['+', '.join(lean_val(x) for x in v)+'])'
    if isinstance(v,dict) and set(v)=={'some'}: return '(.some '+lean_val(v['some'])+')'
    if isinstance(v,dict) and set(v)=={'tuple'}: return '(.tuple ['+', '.join(lean_val(x) for x in v['tuple'])+'])'
    if v=={'unit':True}: return '.unit'
    if isinstance(v,dict) and set(v)=={'str'} and isinstance(v['str'],str) and all(ord(c)<256 for c in v['str']):
        return '(.str ['+', '.join(str(ord(c)) for c in v['str'])+'])'
    if isinstance(v,dict) and set(v)=={'char'} and isinstance(v['char'],int) and not isinstance(v['char'],bool) and 0<=v['char']<256:
        return f'(.int ({v["char"]}))'
    if isinstance(v,dict) and set(v)=={'ctor'} and isinstance(v['ctor'],str) and re.fullmatch('[A-Z][A-Za-z0-9_]*',v['ctor']): return '(.ctor "'+v['ctor']+'")'
    if isinstance(v,dict) and set(v)=={'string'} and isinstance(v['string'],str) and all(32<=ord(c)<=126 and c not in '\\"' for c in v['string']):
        return '(.message "'+v['string']+'")'
    raise ValueError('case argument outside OCaml slice')
def run_oracle(path,cases):
    for _,args in cases:
        for v in args: lean_val(v)
    return oracle.run_oracle(path,cases)
def lean_prepare(translation):
    return translation.replace('import OCaml.Semantics.Interp','import OCaml.Semantics.Interp\nimport Harness.OCaml',1)+'\nset_option maxRecDepth 100000\n'
def lean_case(func,args):
    if not re.fullmatch('[a-z_][A-Za-z0-9_]*',func): raise ValueError('case function name')
    return f'#eval IO.println (Harness.OCaml.outcome (OCaml.run T.program 100000 5000000 "{func}" ['+', '.join(lean_val(x) for x in args)+']))'
def undecided(oracle_line,lean_line): return oracle_line=='TIMEOUT' and lean_line=='FUEL'
def smoke_case():
    return ('let f (xs : int list) : int list * int = (List.rev xs, max_int + 1)\n',[('f',[[0,1]])],'OK ([1,0],-4611686018427387904)')
def oracle_description(): return 'ocamlopt '+ocamltool.version()+' amd64 (63-bit int)'
