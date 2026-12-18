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

"""The JavaScript frontend's classification is complete and consistent (run by
`lang_gates` in `ci/check.sh`; exit 0 only if all hold):

- every ESTree node type of the pinned Acorn (each quoted name on a `type:` line
  of `acorn.d.ts`, read by program) is in `js2lhl.NODES`, and nothing else is;
- every operator of Acorn's operator types (`BinaryOperator`, `UnaryOperator`,
  `LogicalOperator`, `AssignmentOperator`, `UpdateOperator`) is in
  `js2lhl.OPERATORS`, and every `VariableDeclaration` kind in `DECL_KINDS`;
- `Frontend/FEATURES.md` lists exactly those node types, operators and kinds,
  each with the same verdict;
- every rejected node type has a reason;
- every `Conformance/reject/*.js` is rejected for its `// expect-reject:` reason.
Standard library only (plus the pinned Node and Acorn the frontend runs)."""

from __future__ import annotations

import glob
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
JS = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(JS, "Frontend"))
import js2lhl  # noqa: E402

DTS = os.path.join(js2lhl.node_deps(), "node_modules", "acorn", "dist", "acorn.d.ts")

fail: list[str] = []
dts = open(DTS).read()
types = {t for l in re.findall(r"^\s*type: (.*)$", dts, re.M) for t in re.findall(r'"(\w+)"', l)}
if set(js2lhl.NODES) != types:
    fail.append(f"NODES vs acorn.d.ts: missing {sorted(types - set(js2lhl.NODES))}, "
                f"extra {sorted(set(js2lhl.NODES) - types)}")
for k, v in js2lhl.NODES.items():
    if v == js2lhl.REJECTED and not js2lhl.REJECT_REASON.get(k):
        fail.append(f"rejected {k} without a reason")
ops = {}
for name in js2lhl.OPERATORS:
    m = re.search(rf"^export type {name} = (.*)$", dts, re.M)
    if not m:
        fail.append(f"no operator type {name} in acorn.d.ts")
        continue
    ops[name] = set(re.findall(r'"([^"]+)"', m.group(1)))
    if ops[name] != set(js2lhl.OPERATORS[name]):
        fail.append(f"{name}: acorn.d.ts {sorted(ops[name])} vs OPERATORS {sorted(js2lhl.OPERATORS[name])}")
m = re.search(r'^\s*kind: ("var".*)$', dts, re.M)
kinds = set(re.findall(r'"([^"]+)"', m.group(1))) if m else set()
if kinds != set(js2lhl.DECL_KINDS):
    fail.append(f"VariableDeclaration kinds: acorn.d.ts {sorted(kinds)} vs DECL_KINDS {sorted(js2lhl.DECL_KINDS)}")

doc = open(os.path.join(JS, "Frontend", "FEATURES.md")).read()
table = dict(re.findall(r"^\| `(\w+)` \| (\w+) \|", doc, re.M))
if table != js2lhl.NODES:
    diff = {k for k in set(table) | set(js2lhl.NODES) if table.get(k) != js2lhl.NODES.get(k)}
    fail.append(f"FEATURES.md node table disagrees with NODES on {sorted(diff)}")
optable = {(a, b): c for a, b, c in re.findall(r"^\| (\w+) `([^`]+)` \| (\w+) \|", doc, re.M)}
want = {(n, o): v for n, d in js2lhl.OPERATORS.items() for o, v in d.items()}
want.update({("kind", k): v for k, v in js2lhl.DECL_KINDS.items()})
if optable != want:
    diff = {k for k in set(optable) | set(want) if optable.get(k) != want.get(k)}
    fail.append(f"FEATURES.md operator/kind table disagrees on {sorted(diff)}")

rejects = sorted(glob.glob(os.path.join(JS, "Conformance", "reject", "*.js")))
for p in rejects:
    w = re.match(r"// expect-reject: (.*)", open(p).read())
    if not w:
        fail.append(f"{p}: no // expect-reject line")
        continue
    r = subprocess.run([sys.executable, os.path.join(JS, "Frontend", "js2lhl.py"), "--src", p, "--module", "T"],
                       capture_output=True, text=True)
    reasons = re.findall(r"^REJECT (.*)$", r.stderr, re.M)
    pat = r"(?<!\w)" + re.escape(w.group(1).strip()) + r"(?!\w)"
    if r.returncode != 3 or len(reasons) != 1 or not re.search(pat, reasons[0]):
        fail.append(f"{p}: want rejection '{w.group(1)}', got rc={r.returncode} {r.stderr.strip()[-300:]}")
for f in fail:
    print("features_test:", f, file=sys.stderr)
print(f"features_test: {len(types)} node types, {sum(len(v) for v in ops.values())} operators, "
      f"{len(kinds)} declaration kinds, {len(rejects)} rejection programs, {len(fail)} failures")
sys.exit(1 if fail else 0)
