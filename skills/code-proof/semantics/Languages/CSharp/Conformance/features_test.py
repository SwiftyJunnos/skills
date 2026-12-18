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

"""The C# frontend's classification is complete and consistent (run by
`lang_gates` in `ci/check.sh`; exit 0 only if all hold):

- the analyser's table (`Frontend/cs2lhl/Table.cs`) has exactly the kinds the
  pinned toolchain lists, obtained by program (`cs2lhl.py --kinds`: every
  `SyntaxKind` and every `OperationKind` of the pinned Roslyn);
- `Frontend/FEATURES.md` lists exactly those kinds, each with the table's verdict;
- every kind has a reason;
- every `Conformance/reject/*.cs` is rejected (exit 3) for its `// expect-reject:`
  reason, word-bounded in its one `REJECT` line.
Standard library only.
"""

from __future__ import annotations

import concurrent.futures
import glob
import os
import re
import subprocess
import sys

CS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FRONTEND = os.path.join(CS, "Frontend", "cs2lhl.py")

fail = []
out = subprocess.run([sys.executable, FRONTEND, "--kinds"], capture_output=True, text=True)
if out.returncode != 0:
    sys.exit(f"features_test: cs2lhl.py --kinds failed: {out.stderr}")
kinds, table = set(), {}
for line in out.stdout.splitlines():
    if line.startswith("table:"):
        key, verdict, *reason = line[len("table:"):].split(" ")
        table[key] = (verdict, " ".join(reason))
    else:
        kinds.add(line)
if set(table) != kinds:
    fail.append(f"Table.cs vs the toolchain: missing {sorted(kinds - set(table))}, "
                f"extra {sorted(set(table) - kinds)}")
for k, (v, reason) in table.items():
    if v not in ("modelled", "structural", "pattern", "rejected"):
        fail.append(f"{k}: unknown verdict {v}")
    if not reason.strip():
        fail.append(f"{k}: no reason")
doc = open(os.path.join(CS, "Frontend", "FEATURES.md")).read()
rows = {}
for names, verdict in re.findall(r"^\| ((?:`[^`]+`(?:, )?)+) \| (\w+) \|", doc, re.M):
    for n in re.findall(r"`([^`]+)`", names):
        if n in rows:
            fail.append(f"FEATURES.md lists {n} twice")
        rows[n] = verdict
want = {k: v for k, (v, _) in table.items()}
if rows != want:
    diff = sorted(k for k in set(rows) | set(want) if rows.get(k) != want.get(k))
    fail.append(f"FEATURES.md disagrees with Table.cs on {diff[:20]} ({len(diff)} kinds)")
progs = sorted(glob.glob(os.path.join(CS, "Conformance", "reject", "*.cs")))


def check(p: str) -> str | None:
    m = re.match(r"// expect-reject: (.*)", open(p).read())
    if not m:
        return f"{p}: no // expect-reject line"
    r = subprocess.run([sys.executable, FRONTEND, "--src", p, "--module", "T"],
                       capture_output=True, text=True)
    reasons = re.findall(r"^REJECT (.*)$", r.stderr, re.M)
    pat = r"(?<!\w)" + re.escape(m.group(1).strip()) + r"(?!\w)"
    if r.returncode != 3 or len(reasons) != 1 or not re.search(pat, reasons[0]):
        return f"{p}: want rejection '{m.group(1)}', got rc={r.returncode} {r.stderr.strip()[-500:]}"
    return None


with concurrent.futures.ThreadPoolExecutor(8) as ex:
    fail += [f for f in ex.map(check, progs) if f]
for f in fail:
    print("features_test:", f, file=sys.stderr)
print(f"features_test: {len(kinds)} kinds ({sum(k.startswith('syntax:') for k in kinds)} SyntaxKind, "
      f"{sum(k.startswith('op:') for k in kinds)} OperationKind), {len(progs)} rejection programs, "
      f"{len(fail)} failures")
sys.exit(1 if fail else 0)
