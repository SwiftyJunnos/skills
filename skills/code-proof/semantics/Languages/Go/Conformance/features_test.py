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

"""The Go frontend's classification is complete and consistent (run by
`lang_gates` in `ci/check.sh`; exit 0 only if all hold):

- the analyser's table (`Frontend/gotolhl/table.go`) has exactly the kinds the
  pinned toolchain lists, obtained by program (`gotolhl.py --kinds`): every
  go/ast type implementing `ast.Node`, every go/token operator, every
  predeclared identifier of `types.Universe`;
- `Frontend/FEATURES.md` lists exactly those kinds, each with the table's verdict;
- every rejected kind has a reason;
- every `Conformance/reject/*.go` is rejected (exit 3) for its `// expect-reject:`
  reason, word-bounded in its one `REJECT` line.
Standard library only.
"""

from __future__ import annotations

import glob
import os
import re
import subprocess
import sys

GO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FRONTEND = os.path.join(GO, "Frontend", "gotolhl.py")

fail = []
out = subprocess.run([sys.executable, FRONTEND, "--kinds"], capture_output=True, text=True)
if out.returncode != 0:
    sys.exit(f"features_test: gotolhl.py --kinds failed: {out.stderr}")
kinds, table = set(), {}
for line in out.stdout.splitlines():
    if line.startswith("table:"):
        key, verdict, *reason = line[len("table:"):].split(" ")
        table[key] = (verdict, " ".join(reason))
    else:
        kinds.add(line)
if set(table) != kinds:
    fail.append(f"table.go vs the toolchain: missing {sorted(kinds - set(table))}, "
                f"extra {sorted(set(table) - kinds)}")
for k, (v, reason) in table.items():
    if v not in ("modelled", "structural", "pattern", "rejected"):
        fail.append(f"{k}: unknown verdict {v}")
    if not reason.strip():
        fail.append(f"{k}: no reason")
doc = open(os.path.join(GO, "Frontend", "FEATURES.md")).read()
rows = dict(re.findall(r"^\| `([^`]+)` \| (\w+) \|", doc, re.M))
want = {k: v for k, (v, _) in table.items()}
if rows != want:
    diff = sorted(k for k in set(rows) | set(want) if rows.get(k) != want.get(k))
    fail.append(f"FEATURES.md disagrees with table.go on {diff}")
progs = sorted(glob.glob(os.path.join(GO, "Conformance", "reject", "*.go")))
for p in progs:
    m = re.match(r"// expect-reject: (.*)", open(p).read())
    if not m:
        fail.append(f"{p}: no // expect-reject line")
        continue
    r = subprocess.run([sys.executable, FRONTEND, "--src", p, "--module", "T"],
                       capture_output=True, text=True)
    reasons = re.findall(r"^REJECT (.*)$", r.stderr, re.M)
    pat = r"(?<!\w)" + re.escape(m.group(1).strip()) + r"(?!\w)"
    if r.returncode != 3 or len(reasons) != 1 or not re.search(pat, reasons[0]):
        fail.append(f"{p}: want rejection '{m.group(1)}', got rc={r.returncode} {r.stderr.strip()[-500:]}")
for f in fail:
    print("features_test:", f, file=sys.stderr)
print(f"features_test: {len(kinds)} kinds ({sum(k.startswith('node:') for k in kinds)} nodes, "
      f"{sum(k.startswith('op:') for k in kinds)} operators, {sum(k.startswith('id:') for k in kinds)} "
      f"predeclared identifiers), {len(progs)} rejection programs, {len(fail)} failures")
sys.exit(1 if fail else 0)
