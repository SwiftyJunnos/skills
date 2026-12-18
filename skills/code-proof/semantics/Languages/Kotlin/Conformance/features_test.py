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

"""The Kotlin frontend's classification is complete and consistent (run by
`lang_gates` in `ci/check.sh`; exit 0 only if all hold):

- every `org.jetbrains.kotlin.fir.FirElement` class of the pinned compiler jar
  (listed by program: `FirDump.kt`'s `main` under the pinned JDK, with whether it is
  abstract) is in `kinds.NODES`, and nothing else is; a class is `abstract` in the
  table exactly when it is abstract in the jar;
- `Frontend/FEATURES.md` lists exactly those classes, each with the same verdict,
  and every rejected class with `kinds.REJECT_REASON`'s reason;
- every `Conformance/reject/*.kt` is rejected (exit 3, one `REJECT` line) for its
  `// expect-reject:` reason, word-bounded.
Standard library only (plus the pinned toolchain the frontend runs)."""

from __future__ import annotations

import concurrent.futures
import glob
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
KOTLIN = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(KOTLIN, "Frontend"))
import kinds  # noqa: E402
import kt2lhl  # noqa: E402
import toolchain  # noqa: E402

fail: list[str] = []
toolchain.check()
cp = os.pathsep.join([kt2lhl.plugin_jar(), toolchain.compiler_jar(), *toolchain.runtime_classpath()])
r = subprocess.run([toolchain.java(), "-cp", cp, "lhl.firdump.FirDumpKt", toolchain.compiler_jar()],
                   capture_output=True, text=True, env=toolchain.env(), check=True)
pinned = {}
for ln in r.stdout.splitlines():
    name, kind = ln.split()
    pinned[name.removeprefix(kt2lhl.FIR)] = kind
if set(kinds.NODES) != set(pinned):
    fail.append(f"kinds.NODES vs the jar's FIR classes: missing {sorted(set(pinned) - set(kinds.NODES))}, "
                f"extra {sorted(set(kinds.NODES) - set(pinned))}")
for k, v in kinds.NODES.items():
    if v not in (kinds.MODELLED, kinds.PATTERN, kinds.STRUCTURAL, kinds.REJECTED, kinds.ABSTRACT):
        fail.append(f"{k}: unknown verdict {v}")
    if v == kinds.REJECTED and not kinds.REJECT_REASON.get(k):
        fail.append(f"rejected {k} without a reason")
    if k in pinned and (v == kinds.ABSTRACT) != (pinned[k] == "abstract"):
        fail.append(f"{k}: verdict {v} but the jar's class is {pinned[k]}")

doc = open(os.path.join(KOTLIN, "Frontend", "FEATURES.md")).read()
rows = re.findall(r"^\| `(\S+)` \| (\w+) \| (.*) \|$", doc, re.M)
table = {k: v for k, v, _ in rows}
if len(rows) != len(table):
    fail.append("FEATURES.md lists a class twice")
if table != kinds.NODES:
    diff = {k for k in set(table) | set(kinds.NODES) if table.get(k) != kinds.NODES.get(k)}
    fail.append(f"FEATURES.md disagrees with kinds.NODES on {sorted(diff)}")
for k, v, reason in rows:
    if v == kinds.REJECTED and kinds.REJECT_REASON.get(k) != reason:
        fail.append(f"FEATURES.md reason of {k} is not kinds.REJECT_REASON's")

rejects = sorted(glob.glob(os.path.join(KOTLIN, "Conformance", "reject", "*.kt")))


def judge(p: str) -> str | None:
    w = re.match(r"// expect-reject: (.*)", open(p).read())
    if not w:
        return f"{p}: no // expect-reject line"
    r = subprocess.run([sys.executable, os.path.join(KOTLIN, "Frontend", "kt2lhl.py"), "--src", p,
                        "--module", "T"], capture_output=True, text=True)
    reasons = re.findall(r"^REJECT (.*)$", r.stderr, re.M)
    pat = r"(?<!\w)" + re.escape(w.group(1).strip()) + r"(?!\w)"
    if r.returncode != 3 or len(reasons) != 1 or not re.search(pat, reasons[0]):
        return f"{p}: want rejection '{w.group(1)}', got rc={r.returncode} {r.stderr.strip()[-300:]}"
    return None


# Each frontend run is a compiler JVM; a few at a time.
with concurrent.futures.ThreadPoolExecutor(min(8, os.cpu_count() or 1)) as ex:
    fail += [x for x in ex.map(judge, rejects) if x]
for f in fail:
    print("features_test:", f, file=sys.stderr)
print(f"features_test: {len(pinned)} FIR classes ({sum(v == 'concrete' for v in pinned.values())} concrete), "
      f"{len(rows)} FEATURES.md rows, {len(rejects)} rejection programs, {len(fail)} failures")
sys.exit(1 if fail else 0)
