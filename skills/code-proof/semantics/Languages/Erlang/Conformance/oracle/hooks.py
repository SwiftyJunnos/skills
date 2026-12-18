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

"""Erlang plug-in for the shared differential driver. Heap kills are errors."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
HERE = Path(__file__).resolve().parent
FR = HERE.parents[1] / 'Frontend'
sys.path.insert(0,str(FR))
import erltool
sys.path.insert(0,str(HERE.parents[3] / 'Core/Frontend'))
from lean_module import lean_str

COMMENT = '%'
EXT = '.erl'
ORACLE_NAME = 'otp'
FRONTEND = 'Languages/Erlang/Frontend/erl2lhl.py'
BUILD_TARGETS = ['Erlang','Harness.Erlang']
COPY = ['Core','Proofs','Languages','tools','lakefile.toml','lake-manifest.json','lean-toolchain','Core.lean','Proofs.lean']
MUTANT_LEAN_TIMEOUT = 300
UNIT_TARGETS = ['ErlangTests','Harness.Erlang']
GEN_DEV = []
FUEL = 100000
STEPS = 5000000
NAME = re.compile(r'[a-z][A-Za-z0-9_@]{0,254}',re.ASCII)

def check_func(f):
    if not NAME.fullmatch(f) or f.startswith('lhl_') or f == 'module_info':
        raise ValueError('function name outside slice')

def lean_val(v,depth=0):
    if depth > 100: raise ValueError('argument depth')
    if type(v) is int and abs(v) < 10**1000: return f'(.int ({v}))'
    if isinstance(v,list):
        if len(v) > 10000: raise ValueError('argument list size')
        return '(Erlang.vals ['+', '.join(lean_val(x,depth+1) for x in v)+'])'
    if isinstance(v,dict) and set(v)=={'t'} and isinstance(v['t'],list):
        return '(.tuple ['+', '.join(lean_val(x,depth+1) for x in v['t'])+'])'
    if isinstance(v,dict) and set(v)=={'a'} and isinstance(v['a'],str) and NAME.fullmatch(v['a']):
        return f'(.atom {lean_str(v["a"])})'
    raise ValueError(f'case argument outside slice: {v!r}')

def hashed(paths):
    return [[Path(p).name,hashlib.sha256(Path(p).read_bytes()).hexdigest()] for p in paths]

def frontend_identity(frontend):
    fe = Path(frontend).resolve().parent
    return hashed([frontend,fe/'erltool.py',fe/'erl2json.escript',fe.parent/'oracle.toml']) + [erltool.identity()]

def oracle_identity():
    return hashed([HERE/'lhl_run.erl',FR/'erltool.py',FR/'erl2json.escript',erltool.PIN_FILE]) + [erltool.identity(),sorted(erltool.PIN['env'].items())]

SLICE = re.compile(r'^% lhl-slice: (\S+)$',re.M)
def slice_of(path):
    """`% lhl-slice: f/1,g/2`: translate only the reach set of those functions
    (--slice); the oracle compiles and runs the whole program (compile-slice mode,
    whose raw token checks apply per function, to the translated ones only)."""
    m = SLICE.findall(Path(path).read_text())
    if len(m) > 1: raise ValueError('several lhl-slice markers')
    return m[0] if m else None

LINK = re.compile(r'^% lhl-link: (\S+)$',re.M)
def link_of(path):
    """`% lhl-link: lists:foldl/3,...`: translate those OTP stdlib functions into the same
    program (--link); the oracle calls the real installed modules."""
    m = LINK.findall(Path(path).read_text())
    if len(m) > 1: raise ValueError('several lhl-link markers')
    return m[0] if m else None

def translate(path,frontend):
    s = slice_of(path)
    extra = ['--slice',s] if s else []
    if link_of(path): extra += ['--link',link_of(path)]
    r = subprocess.run([sys.executable,frontend,'--src',path,'--module','T',*extra],capture_output=True,text=True,timeout=180)
    return {'rc':r.returncode,'stdout':r.stdout,'stderr':r.stderr}

def run_oracle(path,cases):
    for f,args in cases:
        check_func(f)
        for a in args: lean_val(a)
    with tempfile.TemporaryDirectory(prefix='lhl-erlang-') as d:
        data = erltool.script('compile-slice' if slice_of(path) else 'compile',path,d)
        if 'reject' in data: raise RuntimeError('oracle compile rejected: '+data['reject'])
        r = erltool.invoke('erlc',['+warnings_as_errors','-o',d,HERE/'lhl_run.erl'])
        if r.returncode: raise RuntimeError('oracle helper compile failed: '+r.stdout+r.stderr)
        out = []
        for i,(f,args) in enumerate(cases):
            case = Path(d)/f'case{i}.json'
            case.write_text(json.dumps(args))
            try:
                r = erltool.invoke('erl',['-pa',d,'-run','lhl_run','run',data['module'],f,case],timeout=30)
            except subprocess.TimeoutExpired:
                out.append('TIMEOUT'); continue
            if r.returncode or len(r.stdout.splitlines()) != 1:
                raise RuntimeError('oracle case failed: '+r.stdout+r.stderr)
            out.append(r.stdout.strip())
        return out

def lean_prepare(translation):
    return translation.replace('import Erlang.Semantics.Interp','import Erlang.Semantics.Interp\nimport Harness.Erlang',1)

def lean_case(func,args):
    check_func(func)
    key = lean_str(f'{func}/{len(args)}')
    vs = '['+', '.join(lean_val(a) for a in args)+']'
    return f'#eval IO.println (Harness.Erlang.outcome (Erlang.run T.program {FUEL} {STEPS} {key} {vs}))'

def undecided(oracle,lean):
    return oracle == 'TIMEOUT' and lean == 'FUEL'

def smoke_case():
    return ('-module(smoke).\n-export([f/1]).\nf(X) -> {X, length(X)}.\n',[('f',[[0,1]])],'OK ([0,1],2)')

def oracle_description():
    return 'OTP '+erltool.identity()[0]+' / ERTS 17.1 jit'
