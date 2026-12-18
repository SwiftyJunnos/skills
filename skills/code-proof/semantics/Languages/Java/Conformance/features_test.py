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

"""The Java frontend's classification is complete and consistent (run by
`lang_gates` in `ci/check.sh`; exit 0 only if all hold):

- every `com.sun.source.tree.Tree.Kind` of the pinned JDK (listed by program:
  `JavaDump.java --kinds` under the pinned `java`) is in `kinds.NODES`, and
  nothing else is;
- `Frontend/FEATURES.md` lists exactly those kinds, each with the same verdict;
- every rejected kind has a reason;
- every `Conformance/reject/*.java` is rejected (exit 3, one `REJECT` line) for
  its `// expect-reject:` reason, word-bounded.
Standard library only (plus the pinned JDK the frontend runs)."""

from __future__ import annotations

import glob
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
JAVA = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(JAVA, "Frontend"))
import java2lhl  # noqa: E402
import kinds  # noqa: E402

fail: list[str] = []
home = java2lhl.jdk_home()
java2lhl.check_jdk(home)
r = subprocess.run([os.path.join(home, "bin", "java"), java2lhl.DUMP, "--kinds"],
                   capture_output=True, text=True, env=java2lhl.jdk_env(), check=True)
pinned = r.stdout.split()
if set(kinds.NODES) != set(pinned):
    fail.append(f"kinds.NODES vs Tree.Kind: missing {sorted(set(pinned) - set(kinds.NODES))}, "
                f"extra {sorted(set(kinds.NODES) - set(pinned))}")
for k, v in kinds.NODES.items():
    if v not in (kinds.MODELLED, kinds.PATTERN, kinds.STRUCTURAL, kinds.REJECTED):
        fail.append(f"{k}: unknown verdict {v}")
    if v == kinds.REJECTED and not kinds.REJECT_REASON.get(k):
        fail.append(f"rejected {k} without a reason")

doc = open(os.path.join(JAVA, "Frontend", "FEATURES.md")).read()
rows = re.findall(r"^\| `(\w+)` \| (\w+) \| (.*) \|$", doc, re.M)
table = {k: v for k, v, _ in rows}
if len(rows) != len(table):
    fail.append("FEATURES.md lists a kind twice")
if table != kinds.NODES:
    diff = {k for k in set(table) | set(kinds.NODES) if table.get(k) != kinds.NODES.get(k)}
    fail.append(f"FEATURES.md disagrees with kinds.NODES on {sorted(diff)}")
for k, v, reason in rows:
    if v == kinds.REJECTED and kinds.REJECT_REASON.get(k) != reason:
        fail.append(f"FEATURES.md reason of {k} is not kinds.REJECT_REASON's")

rejects = sorted(glob.glob(os.path.join(JAVA, "Conformance", "reject", "*.java")))
for p in rejects:
    w = re.match(r"// expect-reject: (.*)", open(p).read())
    if not w:
        fail.append(f"{p}: no // expect-reject line")
        continue
    r = subprocess.run([sys.executable, os.path.join(JAVA, "Frontend", "java2lhl.py"), "--src", p,
                        "--module", "T"], capture_output=True, text=True)
    reasons = re.findall(r"^REJECT (.*)$", r.stderr, re.M)
    pat = r"(?<!\w)" + re.escape(w.group(1).strip()) + r"(?!\w)"
    if r.returncode != 3 or len(reasons) != 1 or not re.search(pat, reasons[0]):
        fail.append(f"{p}: want rejection '{w.group(1)}', got rc={r.returncode} {r.stderr.strip()[-300:]}")
for f in fail:
    print("features_test:", f, file=sys.stderr)
print(f"features_test: {len(pinned)} Tree.Kind values, {len(rows)} FEATURES.md rows, "
      f"{len(rejects)} rejection programs, {len(fail)} failures")
sys.exit(1 if fail else 0)
