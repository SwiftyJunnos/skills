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

"""The Python frontend's classification is complete and consistent:

- every concrete node class of the running (pinned) interpreter's `ast` module is
  in `py2lhl.NODES`, and nothing else is;
- `Frontend/FEATURES.md` lists exactly those classes, each with the same verdict;
- every rejected class has a reason;
- every `Conformance/reject/*.py` is rejected for its `# expect-reject:` reason.
Exit 1 on any failure. Standard library only.
"""

from __future__ import annotations

import ast
import glob
import os
import re
import subprocess
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PY = os.path.join(REPO, "Languages", "Python")
sys.path.insert(0, os.path.join(PY, "Frontend"))
import py2lhl  # noqa: E402

fail = []
# `Constant`'s only subclasses are the deprecated aliases (`Num`, `Str`, `Bytes`,
# `NameConstant`, `Ellipsis`), which `ast.parse` never produces.
DEPRECATED_SUBCLASSES = {"Constant"}
concrete = {n for n in dir(ast) if isinstance(getattr(ast, n), type)
            and issubclass(getattr(ast, n), ast.AST) and n != "AST"
            and (not getattr(ast, n).__subclasses__() or n in DEPRECATED_SUBCLASSES)}
if set(py2lhl.NODES) != concrete:
    fail.append(f"NODES vs ast: missing {sorted(concrete - set(py2lhl.NODES))}, "
                f"extra {sorted(set(py2lhl.NODES) - concrete)}")
for k, v in py2lhl.NODES.items():
    if v == py2lhl.REJECTED and not py2lhl.REJECT_REASON.get(k):
        fail.append(f"rejected {k} without a reason")
doc = open(os.path.join(PY, "Frontend", "FEATURES.md")).read()
table = dict(re.findall(r"^\| `(\w+)` \| (\w+) \|", doc, re.M))
if table != py2lhl.NODES:
    diff = {k for k in set(table) | set(py2lhl.NODES) if table.get(k) != py2lhl.NODES.get(k)}
    fail.append(f"FEATURES.md disagrees with NODES on {sorted(diff)}")
for p in sorted(glob.glob(os.path.join(PY, "Conformance", "reject", "*.py"))):
    want = re.match(r"# expect-reject: (.*)", open(p).read())
    if not want:
        fail.append(f"{p}: no # expect-reject line")
        continue
    r = subprocess.run([sys.executable, os.path.join(PY, "Frontend", "py2lhl.py"),
                        "--src", p, "--module", "T"], capture_output=True, text=True)
    # The reason must appear, word-bounded, in the frontend's `REJECT <reason>`
    # line of a rejection (exit 3); a crash's traceback never matches.
    reasons = re.findall(r"^REJECT (.*)$", r.stderr, re.M)
    pat = r"(?<!\w)" + re.escape(want.group(1).strip()) + r"(?!\w)"
    if r.returncode != 3 or len(reasons) != 1 or not re.search(pat, reasons[0]):
        fail.append(f"{p}: want rejection '{want.group(1)}', got rc={r.returncode} {r.stderr.strip()}")
for f in fail:
    print("pyfeatures_test:", f, file=sys.stderr)
print(f"pyfeatures_test: {len(concrete)} node classes, "
      f"{len(glob.glob(os.path.join(PY, 'Conformance', 'reject', '*.py')))} rejection programs, "
      f"{len(fail)} failures")
sys.exit(1 if fail else 0)
