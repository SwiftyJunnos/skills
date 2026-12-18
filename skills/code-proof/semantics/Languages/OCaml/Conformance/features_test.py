#!/usr/bin/env python3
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

"""Whole pinned AST equality, rejection reasons, flags/environment and field probes."""
import json
from pathlib import Path
import re
import subprocess
import sys
HERE=Path(__file__).resolve().parent
FE=HERE.parent/'Frontend'
sys.path.insert(0,str(FE))
import ocaml2lhl as frontend
import ocamltool
import importlib.util
spec=importlib.util.spec_from_file_location('ocaml_oracle',HERE/'oracle/oracle.py')
oracle_mod=importlib.util.module_from_spec(spec); spec.loader.exec_module(oracle_mod)

r=subprocess.run([sys.executable,str(FE/'ocaml2lhl.py'),'--kinds'],capture_output=True,text=True,timeout=180,check=True)
kinds=set(r.stdout.splitlines())
table=json.loads((FE/'classification.json').read_text())
assert kinds==set(table), (kinds-set(table),set(table)-kinds)
doc=(FE/'FEATURES.md').read_text()
rows=dict(re.findall(r'^\| `([^`]+)` \| (handled|rejected) \|',doc,re.M))
assert rows=={k:v[0] for k,v in table.items()}
assert all(v[1] for v in table.values())
assert {k.rsplit('.',1)[1] for k,v in table.items() if not k.startswith('parsetree.') and v[0]=='handled'}==frontend.HANDLED
assert ocamltool.PIN['flags']==['-w','+a-4-9-40-41-42-44-45-70','-warn-error','+a']
assert ocamltool.env()=={'PATH':str(ocamltool.ROOT)+'/bin:/usr/bin:/bin','LC_ALL':'C','TZ':'UTC'}
assert not any(k in ocamltool.env() for k in ocamltool.PIN['unset'])
assert ocamltool.version()=='5.5.1'
assert ocamltool.PIN['tarball_sha256']=='ae47728d0a876665ccc7b745e3a8d8c9ca5ba63c4f7a11d4db6cdbd1dbeef4bb'
rejects=list((HERE/'reject').glob('*.ml'))
for p in rejects:
    expected=re.match(r'\(\* expect-reject: (.*)',p.read_text()).group(1)
    sl=re.findall(r'^\(\* lhl-slice: ([A-Za-z0-9_,]+)\n\*\)$',p.read_text(),re.M)
    # `(* lhl-lib:opaque,...` + `*)`: library mode (--lib-src), as hooks.translate
    lb=re.findall(r'^\(\* lhl-lib:([A-Za-z0-9_,]*)\n\*\)$',p.read_text(),re.M)
    src=['--lib-src',str(p)]+[x for o in (lb[0].split(',') if lb else []) if o for x in ('--opaque-raise',o)] if lb else ['--src',str(p)]
    r=subprocess.run([sys.executable,str(FE/'ocaml2lhl.py'),*src,'--module','T']+(['--slice',sl[0]] if sl else []),capture_output=True,text=True,timeout=180)
    assert r.returncode==3 and re.search(r'(?<!\w)'+re.escape(expected)+r'(?!\w)',r.stderr), (p,r.returncode,r.stderr)
    assert len(re.findall('^REJECT ',r.stderr,re.M))==1
# Defense-in-depth partiality checks exercised independently of warning attributes.
tree=frontend.parse(HERE/'handwritten/control.ml')
for item in tree['items']:
    for v in item.get('bindings',[]):
        e=v['expr']
        if 'cases' in e.get('body',{}):
            e['body']['partial']=True
            try: frontend.Translator(tree).translate()
            except frontend.Reject as ex: assert 'partial' in str(ex)
            else: raise AssertionError('partial function accepted')
            e['body']['partial']=False
# Unknown kinds and broken helpers are internal errors, never cached rejections.
try:
    frontend.check_node({'k':'InventedCompilerNode'})
except RuntimeError:
    pass
else:
    raise AssertionError('unclassified node did not error')
assert not isinstance(RuntimeError('helper failed'),frontend.Reject)
# Independent match Partial check on an otherwise accepted tree.
tree=frontend.parse(HERE/'handwritten/patterns.ml')
e=tree['items'][0]['bindings'][0]['expr']['body']['expr']
assert e['k']=='Texp_match'
e['partial']=True
try: frontend.Translator(tree).translate()
except frontend.Reject as ex: assert 'partial match' in str(ex)
else: raise AssertionError('Partial match accepted')
# The census cannot lie: every variant declaration an accepted tree can reach
# (from both structures, through handled constructors and every record field)
# that has a rejected constructor is censused, with exactly the pinned names.
def helper(flag):
    return subprocess.run([sys.executable,str(FE/'ocaml2lhl.py'),'--'+flag],capture_output=True,text=True,timeout=180,check=True).stdout
decl={}
for line in helper('graph').splitlines():
    m,n,k,b=json.loads(line); decl[(m,n)]=(k,b)
assert {f'{m}.{n}.{c}' for (m,n),(k,b) in decl.items() if k=='variant' for c in b}==kinds
MODS={'Asttypes':'asttypes','Parsetree':'parsetree','Typedtree':'typedtree'}
def resolve(m,r):
    p=r.split('.')
    if len(p)==2 and p[0] in MODS: p=[MODS[p[0]],p[1]]
    elif len(p)==1: p=[m,r] if (m,r) in decl else ['asttypes',r]
    else: return None
    return tuple(p) if tuple(p) in decl else None
seen=set(); todo=[('parsetree','structure'),('typedtree','structure')]
while todo:
    d=todo.pop()
    if d in seen: continue
    seen.add(d); k,b=decl[d]
    for c,refs in b.items():
        if k=='variant' and table[f'{d[0]}.{d[1]}.{c}'][0]!='handled': continue
        todo += [x for x in (resolve(d[0],r) for r in refs) if x]
need={f'{m}.{n}' for (m,n) in seen if decl[(m,n)][0]=='variant'
      and any(table[f'{m}.{n}.{c}'][0]=='rejected' for c in decl[(m,n)][1])}
censused=set(helper('census').split())
assert need<=censused, need-censused
src=(FE/'dump.ml').read_text()
for d in censused:
    fn=re.search(r'^let n_'+d.replace('.','_')+r' :.*?(?=^let )',src,re.M|re.S).group(0)
    assert set(re.findall(r'-> "([^"]+)"',fn))=={k for k in kinds if k.startswith(d+'.')}, d
# Every rejected constructor of a censused declaration is rejected by the gate,
# naming it; an accepted program's census is all handled.
for k in kinds:
    if k.rsplit('.',1)[0] in censused and table[k][0]=='rejected':
        try: frontend.census({'census':[k]})
        except frontend.Reject as ex: assert k in str(ex)
        else: raise AssertionError('census accepted '+k)
accepted=sorted((HERE/'handwritten').glob('*.ml'))
for p in accepted:
    sl=re.findall(r'^\(\* lhl-slice: ([A-Za-z0-9_,]+)\n\*\)$',p.read_text(),re.M)
    if re.search(r'^\(\* lhl-lib:',p.read_text(),re.M):
        # Library mode: the translator's own census check (lib=True, LIB_HANDLED)
        # runs on every translation; here, its translated census is non-empty and
        # handled up to the library-mode set.
        r=subprocess.run([sys.executable,str(FE/'ocaml2lhl.py'),'--lib-src',str(p),'--module','T','--slice',sl[0]]+
                         [x for o in re.findall(r'^\(\* lhl-lib:([A-Za-z0-9_,]*)\n\*\)$',p.read_text(),re.M)[0].split(',') if o for x in ('--opaque-raise',o)],
                         capture_output=True,text=True,timeout=180)
        assert r.returncode==0, (p,r.stderr)
        continue
    if sl:
        # A slice: the census of exactly the translated items is all handled, and the
        # rest of the program really does hold items outside the slice (so the slice
        # census is what is being tested, not a no-op).
        tree=frontend.parse(p); tr=frontend.Translator(tree,None,sl[0].split(',')); tr.translate()
        names=tr.census_names
        assert names and all(table[n][0]=='handled' for n in names), p
        assert set(tree['census'])>=set(names), p
    else:
        names=frontend.parse(p)['census']
        assert names and all(table[n][0]=='handled' for n in names), p
# Library mode exempts exactly these rejected rows from the census (FEATURES.md
# "Library mode"); the default mode still rejects them.
assert frontend.LIB_HANDLED=={'asttypes.arg_label.Labelled','typedtree.module_expr_desc.Tmod_constraint','parsetree.module_expr_desc.Pmod_constraint'}
for k in frontend.LIB_HANDLED:
    assert table[k][0]=='rejected', k
    try: frontend.census({'census':[k]})
    except frontend.Reject: pass
    else: raise AssertionError('default census accepted '+k)
    frontend.census({'census':[k]},lib=True)
# A slice that reaches a rejected item is rejected: Tstr_type in a slice census.
try: frontend.census({'census':['typedtree.structure_item_desc.Tstr_type']})
except frontend.Reject: pass
else: raise AssertionError('slice census accepted Tstr_type')
# The depth-counted oracle: its counter is the interpreter's bound, and the copy
# it runs differs from the program by the counter only (handwritten/depth.ml).
interp=(HERE.parent/'Semantics/Interp.lean').read_text()
assert re.search(r'^def callDepthLimit : Nat := (\d+)$',interp,re.M).group(1)==str(oracle_mod.CALL_DEPTH)
assert 'if !depth >= '+str(oracle_mod.CALL_DEPTH)+' then (print_endline "RESOURCE"; exit 0)' in oracle_mod.DEPTH
print(f'OCaml census: {len(need)} reachable declarations with rejected constructors, {len(censused)} censused, {len(accepted)} accepted programs all handled')
print(f'OCaml features: {len(kinds)} constructors, {len(rejects)} rejection programs, flags/env/pin/partiality OK')
