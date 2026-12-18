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

"""The TypeScript frontend's classification is complete and consistent (run by
`lang_gates` in `ci/check.sh`; exit 0 only if all hold):

- every value of the pinned TypeScript 7.0.2's `SyntaxKind` enum (read by program
  from the package, `dist/enums/syntaxKind.enum.js`, under the pinned Node) is in
  `ts2lhl.KINDS` under its first name, and nothing else is; the aliases (other
  names of the same value, such as `FirstToken`) are listed in `FEATURES.md`;
- `Frontend/FEATURES.md` lists exactly those kinds, each with the same verdict;
- every rejected kind has a reason;
- every `Conformance/reject/*.ts` is rejected for its `// expect-reject:` reason.
The operators, declaration kinds and ESTree node types of the emitted JavaScript
are the JavaScript frontend's (`Languages/JavaScript/Conformance/features_test.py`).
Standard library only (plus the pinned tsc, TypeScript package, Node and Acorn)."""

from __future__ import annotations

import glob
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TS = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(TS, "Frontend"))
import ts2lhl  # noqa: E402
import tsproject  # noqa: E402

tsproject.need_ts_dir()
ENUM = os.path.join(tsproject.PKG, "dist", "enums", "syntaxKind.enum.js")
SCRIPT = """
import(process.argv[1]).then((m) => {
  const S = m.SyntaxKind;
  const out = {};
  for (const n of Object.keys(S)) if (isNaN(+n)) (out[S[n]] ??= []).push(n);
  process.stdout.write(JSON.stringify(out));
});
"""

fail: list[str] = []
r = subprocess.run([ts2lhl.js2lhl.node_bin(), "-e", SCRIPT, ENUM], capture_output=True, text=True,
                   check=True, env={"NODE_OPTIONS": ""})
by_value: dict[str, list[str]] = json.loads(r.stdout)
first = {ns[0] for ns in by_value.values()}
aliases = {n: ns[0] for ns in by_value.values() for n in ns[1:]}
n_names = sum(len(ns) for ns in by_value.values())
if set(ts2lhl.KINDS) != first:
    fail.append(f"KINDS vs SyntaxKind: missing {sorted(first - set(ts2lhl.KINDS))}, "
                f"extra {sorted(set(ts2lhl.KINDS) - first)}")
for k, (v, why) in ts2lhl.KINDS.items():
    if v not in (ts2lhl.JS, ts2lhl.ERASED, ts2lhl.STRUCTURAL, ts2lhl.REJECTED):
        fail.append(f"{k}: verdict {v}")
    if v == ts2lhl.REJECTED and not why:
        fail.append(f"rejected {k} without a reason")

doc = open(os.path.join(TS, "Frontend", "FEATURES.md")).read()
table = {m[0]: m[1] for m in re.findall(r"^\| `(\w+)` \| (\w+) \|", doc, re.M)}
want = {k: v for k, (v, _) in ts2lhl.KINDS.items()}
if table != want:
    diff = {k for k in set(table) | set(want) if table.get(k) != want.get(k)}
    fail.append(f"FEATURES.md kind table disagrees with KINDS on {sorted(diff)}")
doc_aliases = dict(re.findall(r"^\| `(\w+)` = `(\w+)` \|", doc, re.M))
if doc_aliases != aliases:
    diff = {k for k in set(doc_aliases) | set(aliases) if doc_aliases.get(k) != aliases.get(k)}
    fail.append(f"FEATURES.md alias table disagrees with the enum on {sorted(diff)}")

rejects = sorted(glob.glob(os.path.join(TS, "Conformance", "reject", "*.ts")))
for p in rejects:
    w = re.match(r"// expect-reject: (.*)", open(p).read())
    if not w:
        fail.append(f"{p}: no // expect-reject line")
        continue
    r = subprocess.run([sys.executable, os.path.join(TS, "Frontend", "ts2lhl.py"), "--src", p, "--module", "T"],
                       capture_output=True, text=True)
    reasons = re.findall(r"^REJECT (.*)$", r.stderr, re.M)
    pat = r"(?<!\w)" + re.escape(w.group(1).strip()) + r"(?!\w)"
    if r.returncode != 3 or len(reasons) != 1 or not re.search(pat, reasons[0]):
        fail.append(f"{p}: want rejection '{w.group(1)}', got rc={r.returncode} {r.stderr.strip()[-300:]}")
for f in fail:
    print("features_test:", f, file=sys.stderr)
print(f"features_test: {n_names} SyntaxKind names, {len(by_value)} values ({len(aliases)} aliases), "
      f"{len(rejects)} rejection programs, {len(fail)} failures")
sys.exit(1 if fail else 0)
