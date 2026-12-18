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

"""The extended slice's evidence (ocaml2lhl.py --extended): every extended_reject/*.ml
program is rejected by the extended frontend for its stated reason, exactly once; every
extended/*.ml program agrees with the oracle (tools/langdriver.py difftest, through the
`lhl-extended` marker). The base folders handwritten/ and reject/ are untouched, so the
features test keeps checking the base policy. ci/check.sh does not run this script; run
it directly when using --extended."""
from pathlib import Path
import re
import subprocess
import sys
HERE = Path(__file__).resolve().parent
FE = HERE.parent / 'Frontend' / 'ocaml2lhl.py'
bad = 0
progs = sorted((HERE / 'extended_reject').glob('*.ml'))
for p in progs:
    expected = re.match(r'\(\* expect-reject: (.*)', p.read_text()).group(1)
    flags = ['--closures'] if re.search(r'^\(\* lhl-closures\n\*\)$', p.read_text(), re.M) else []
    if re.search(r'^\(\* lhl-adt\n\*\)$', p.read_text(), re.M): flags += ['--adt']
    if re.search(r'^\(\* lhl-heap\n\*\)$', p.read_text(), re.M): flags += ['--heap']
    if re.search(r'^\(\* lhl-strings\n\*\)$', p.read_text(), re.M): flags += ['--strings']
    if re.search(r'^\(\* lhl-sort\n\*\)$', p.read_text(), re.M): flags += ['--sort']
    if re.search(r'^\(\* lhl-intconv\n\*\)$', p.read_text(), re.M): flags += ['--intconv']
    for h in re.findall(r'^\(\* lhl-hidden-arg: ([A-Za-z0-9_.:]+)\n\*\)$', p.read_text(), re.M): flags += ['--hidden-arg', h]
    for sl in re.findall(r'^\(\* lhl-slice: ([A-Za-z0-9_,]+)\n\*\)$', p.read_text(), re.M): flags += ['--slice', sl]
    r = subprocess.run([sys.executable, str(FE), '--extended', *flags, '--src', str(p), '--module', 'T'],
                       capture_output=True, text=True, timeout=180)
    ok = r.returncode == 3 and re.search(r'(?<!\w)' + re.escape(expected) + r'(?!\w)', r.stderr) \
        and len(re.findall('^REJECT ', r.stderr, re.M)) == 1
    if not ok:
        bad += 1; print('FAIL', p.name, expected, r.returncode, r.stderr.strip()[-300:])
import json
acc = sorted((HERE / 'extended').glob('*.ml'))
repo = HERE.parents[2]
r = subprocess.run([sys.executable, str(repo / 'tools/langdriver.py'), '--lang', 'OCaml', '--jobs', '8', *map(str, acc)],
                   capture_output=True, text=True, timeout=3000, cwd=repo)
verdicts = [json.loads(l) for l in r.stdout.splitlines() if l.startswith('{') and '"verdict"' in l]
cases = 0
for v in verdicts:
    if v['verdict'] != 'agree': bad += 1; print('FAIL difftest', json.dumps(v)[:500])
    else: cases += v['cases']
if len(verdicts) != len(acc): bad += 1; print('FAIL difftest: missing verdicts', r.stderr[-500:])
print(f'OCaml extended: {len(progs)} rejection programs, {len(acc)} programs agree ({cases} cases), {bad} failures')
sys.exit(1 if bad else 0)
