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

"""The Swift frontend's classification is complete and consistent (run by
`lang_gates` in `ci/check.sh`; exit 0 only if all hold):

- every concrete AST node kind of the pinned compiler (listed by program:
  `Frontend/nodedefs.py` over the sha256-pinned `{Expr,Stmt,Decl,Pattern}Nodes.def`
  and `ASTDumper.cpp` of `upstream_commit`) is in `kinds.NODES`, and nothing else is;
- `Frontend/FEATURES.md` lists exactly those kinds, each with the same verdict, and
  every rejected kind with `kinds.NODES`'s reason;
- every `Conformance/reject/*.swift` is rejected (exit 3, one `REJECT` line) for its
  `// expect-reject:` reason, word-bounded.
The node sources are read from `$LEANSEM_SWIFT_SRC` if set, else fetched (proxy
variables honoured). Standard library only (plus the pinned toolchain)."""

from __future__ import annotations

import concurrent.futures
import glob
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SWIFT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(SWIFT, "Frontend"))
import kinds  # noqa: E402
import nodedefs  # noqa: E402
import toolchain  # noqa: E402

fail: list[str] = []
toolchain.check()
pinned = nodedefs.nodes()
if set(kinds.NODES) != set(pinned):
    fail.append(f"kinds.NODES vs the pinned node kinds: missing {sorted(set(pinned) - set(kinds.NODES))}, "
                f"extra {sorted(set(kinds.NODES) - set(pinned))}")
for k, (v, reason, cat, name) in kinds.NODES.items():
    if v not in (kinds.MODELLED, kinds.PATTERN, kinds.STRUCTURAL, kinds.REJECTED):
        fail.append(f"{k}: unknown verdict {v}")
    if (v == kinds.REJECTED) != bool(reason):
        fail.append(f"{k}: a rejection needs a reason, and only a rejection has one")
    if k in pinned and pinned[k] != (cat, name):
        fail.append(f"{k}: kinds.py says {cat} {name}, the pinned sources {pinned[k]}")

doc = open(os.path.join(SWIFT, "Frontend", "FEATURES.md")).read()
rows = re.findall(r"^\| `(\S+)` \| (\w+) \| (\w+) \| (\w+) \| (.*) \|$", doc, re.M)
table = {k: (v, c, n, r) for k, c, n, v, r in rows}
if len(rows) != len(table):
    fail.append("FEATURES.md lists a kind twice")
for k in set(table) | set(kinds.NODES):
    if k not in table or k not in kinds.NODES:
        fail.append(f"FEATURES.md and kinds.NODES disagree on the presence of {k}")
        continue
    v, c, n, r = table[k]
    kv, kr, kc, kn = kinds.NODES[k]
    if (v, c, n) != (kv, kc, kn) or (kv == kinds.REJECTED and r != kr):
        fail.append(f"FEATURES.md row of {k} is not kinds.NODES's")

rejects = sorted(glob.glob(os.path.join(SWIFT, "Conformance", "reject", "*.swift")))


def judge(p: str) -> str | None:
    w = re.match(r"// expect-reject: (.*)", open(p).read())
    if not w:
        return f"{p}: no // expect-reject line"
    r = subprocess.run([sys.executable, os.path.join(SWIFT, "Frontend", "swift2lhl.py"), "--src", p,
                        "--module", "T"], capture_output=True, text=True)
    reasons = re.findall(r"^REJECT (.*)$", r.stderr, re.M)
    pat = r"(?<!\w)" + re.escape(w.group(1).strip()) + r"(?!\w)"
    if r.returncode != 3 or len(reasons) != 1 or not re.search(pat, reasons[0]):
        return f"{p}: want rejection '{w.group(1)}', got rc={r.returncode} {r.stderr.strip()[-300:]}"
    return None


with concurrent.futures.ThreadPoolExecutor(min(8, os.cpu_count() or 1)) as ex:
    fail += [x for x in ex.map(judge, rejects) if x]
for f in fail:
    print("features_test:", f, file=sys.stderr)
print(f"features_test: {len(pinned)} AST node kinds, {len(rows)} FEATURES.md rows, "
      f"{len(rejects)} rejection programs, {len(fail)} failures")
sys.exit(1 if fail else 0)
