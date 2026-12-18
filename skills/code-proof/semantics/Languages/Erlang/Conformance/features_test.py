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

"""Inventory equality from pinned erl_parse declarations; reasoned rejects."""
from pathlib import Path
import re
import subprocess
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'Frontend'))
import erltool
import erl2lhl

kinds = erltool.script('kinds')
assert len(kinds) == len(set(kinds))
# Cross-check operators directly against the installed parser grammar.
yrls = list((erltool.prefix()/'lib/erlang/lib').glob('stdlib-*/src/erl_parse.yrl'))
assert len(yrls) == 1, 'pinned parser grammar missing or ambiguous'
grammar = yrls[0].read_text()
for arity in ('binary','unary'):
    declaration = re.search(r'-type '+arity+r'_op\(\) :: (.*?)\.',grammar,re.S).group(1)
    ops = {arity+':'+s for s in re.findall(r"'([^']+)'",declaration)}
    assert ops == {k for k in kinds if k.startswith(arity+':')}
want = erl2lhl.classification(kinds)
doc = (HERE.parent/'Frontend/FEATURES.md').read_text()
rows = re.findall(r'^\| `([^`]+)` \| (handled|rejected) \| ([^|]+) \|$',doc,re.M)
actual = {k:(v,r.strip()) for k,v,r in rows}
fail = []
if actual != want or len(rows)!=len(actual): fail.append('FEATURES.md != pinned inventory + classification')
rejects = sorted((HERE/'reject').glob('*.erl'))
for p in rejects:
    reason = re.match(r'% expect-reject: (.*)',p.read_text()).group(1)
    sl = re.findall(r'^% lhl-slice: (\S+)$',p.read_text(),re.M)
    extra = ['--slice',sl[0]] if sl else []
    lk = re.findall(r'^% lhl-link: (\S+)$',p.read_text(),re.M)
    if lk: extra += ['--link',lk[0]]
    r = subprocess.run([sys.executable,str(HERE.parent/'Frontend/erl2lhl.py'),'--src',str(p),'--module','T',*extra],capture_output=True,text=True,timeout=180)
    lines = r.stderr.splitlines()
    if r.returncode != 3 or len(lines)!=1 or not lines[0].startswith('REJECT ') or reason not in lines[0]:
        fail.append(f'{p.name}: wanted {reason!r}, rc={r.returncode} {r.stderr[-300:]}')
for f in fail: print('features_test: '+f,file=sys.stderr)
print(f'features_test: {len(kinds)} declared kinds, {len(rejects)} rejects, {len(fail)} failures')
sys.exit(bool(fail))
