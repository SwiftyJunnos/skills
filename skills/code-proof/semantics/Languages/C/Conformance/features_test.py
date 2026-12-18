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

"""The C frontend's classification is complete and consistent (run by
`lang_gates` in `ci/check.sh`; exit 0 only if all hold):

- the inventories are read BY PROGRAM from the pinned clang's own headers
  (`Frontend/kinds.py`: `StmtNodes.inc`, `DeclNodes.inc`, `TypeNodes.inc`,
  `CommentNodes.inc`, `OperationKinds.def`, `AttrList.inc`) and have the sizes
  of the pinned clang 21.1.0 (256 statement/expression, 90 declaration, 59
  type, 12 comment kinds, 69 casts, 33 binary and 14 unary operators, 443
  attributes);
- every kind has a verdict, and every rejected kind a reason;
- `Frontend/FEATURES.md` contains exactly `kinds.markdown()` (the generated
  table) between its markers;
- the frontend's own dispatch tables agree with the classification: the
  statement/expression kinds `c2lhl.py` dispatches on are exactly the handled
  ones, and its compound-assignment and arithmetic tables cover exactly the
  handled operators;
- every `Conformance/reject/*.c` is rejected (exit 3, one `REJECT` line) for
  its `// expect-reject:` reason, word-bounded;
- the case runner's argument-conversion fuel (`C.typeFuel`,
  `Semantics/Run.lean`) is at least the frontend's `MAX_TYPE_DEPTH`;
- the oracle's case outcome (`hooks.case_outcome`, `split_outcome`): sanitizer
  UB decides, every build's outcome shown in a note never compared; any other
  disagreement is `MODES`;
- a toolchain that is not the pin is exit 1 (never a rejection).
Standard library only (plus the pinned toolchain)."""

from __future__ import annotations

import concurrent.futures
import glob
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
C_DIR = os.path.dirname(HERE)
FRONTEND = os.path.join(C_DIR, "Frontend", "c2lhl.py")
sys.path.insert(0, os.path.join(C_DIR, "Frontend"))
import c2lhl  # noqa: E402
import kinds  # noqa: E402
import toolchain  # noqa: E402

PINNED_SIZES = {"stmt": 256, "decl": 90, "type": 59, "comment": 12, "cast": 69, "binop": 33, "unop": 14,
                "attr": 443}

fail: list[str] = []
toolchain.check()
inv = kinds.inventory()
sizes = {k: len(v) for k, v in inv.items()}
if sizes != PINNED_SIZES:
    fail.append(f"inventory sizes {sizes}, not the pinned clang's {PINNED_SIZES}")
rows = kinds.table()
for cat, k, v, r in rows:
    if v not in (kinds.HANDLED, kinds.IGNORED, kinds.REJECTED):
        fail.append(f"{cat} {k}: unknown verdict {v}")
    if v == kinds.REJECTED and not r:
        fail.append(f"{cat} {k}: unclassified (rejected without a reason)")
    if v == kinds.HANDLED and r:
        fail.append(f"{cat} {k}: handled with a reason")

# Every name a handled table mentions exists in the pinned inventory.
names = {c: {x[0] if isinstance(x, tuple) else x for x in inv[c]} for c in inv}
for cat, table in (("stmt", kinds.STMT_HANDLED), ("decl", kinds.DECL_HANDLED), ("type", kinds.TYPE_HANDLED),
                   ("cast", kinds.CAST_HANDLED), ("binop", kinds.BINOP_HANDLED), ("unop", kinds.UNOP_HANDLED),
                   ("binop", set(kinds.BINOP_REJECTED)), ("unop", set(kinds.UNOP_REJECTED))):
    for k in sorted(table - names[cat]):
        fail.append(f"kinds.py names {cat} {k}, which the pinned clang does not have")

# The frontend dispatches on exactly the handled statement/expression kinds.
if c2lhl.DISPATCHED != kinds.STMT_HANDLED:
    fail.append(f"c2lhl dispatch vs kinds.STMT_HANDLED: only dispatched {sorted(c2lhl.DISPATCHED - kinds.STMT_HANDLED)}, "
                f"only handled {sorted(kinds.STMT_HANDLED - c2lhl.DISPATCHED)}")
spell = dict(inv["binop"])
handled_spellings = {spell[k] for k in kinds.BINOP_HANDLED}
frontend_spellings = set(c2lhl.ARITH) | set(c2lhl.CMP) | set(c2lhl.COMPOUND_OPS) | {"&&", "||", "=", ","}
if handled_spellings != frontend_spellings:
    fail.append(f"binary operators: kinds.py handles {sorted(handled_spellings)}, c2lhl translates {sorted(frontend_spellings)}")

doc = open(os.path.join(C_DIR, "Frontend", "FEATURES.md")).read()
m = re.search(r"<!-- generated: kinds\.py --markdown -->\n(.*?)\n<!-- end generated -->", doc, re.S)
if not m:
    fail.append("FEATURES.md has no generated table between its markers")
elif m.group(1).strip() != kinds.markdown().strip():
    fail.append("FEATURES.md's table is not kinds.markdown() (regenerate: python3 Languages/C/Frontend/kinds.py --markdown)")

# The case runner's conversion fuel covers every type the frontend admits.
m = re.search(r"^def typeFuel : Nat := (\d+)$", open(os.path.join(C_DIR, "Semantics", "Run.lean")).read(), re.M)
if not m:
    fail.append("Semantics/Run.lean has no `def typeFuel : Nat := <n>`")
elif int(m.group(1)) < c2lhl.MAX_TYPE_DEPTH:
    fail.append(f"C.typeFuel {m.group(1)} < c2lhl.MAX_TYPE_DEPTH {c2lhl.MAX_TYPE_DEPTH}")

rejects = sorted(glob.glob(os.path.join(C_DIR, "Conformance", "reject", "*.c")))


def judge(p: str) -> str | None:
    w = re.match(r"// expect-reject: (.*)", open(p).read())
    if not w:
        return f"{p}: no // expect-reject line"
    r = subprocess.run([sys.executable, FRONTEND, "--src", p, "--module", "T"], capture_output=True, text=True)
    reasons = re.findall(r"^REJECT (.*)$", r.stderr, re.M)
    pat = r"(?<!\w)" + re.escape(w.group(1).strip()) + r"(?!\w)"
    if r.returncode != 3 or len(reasons) != 1 or not re.search(pat, reasons[0]):
        return f"{p}: want rejection '{w.group(1)}', got rc={r.returncode} {r.stderr.strip()[-300:]}"
    return None


with concurrent.futures.ThreadPoolExecutor(min(8, os.cpu_count() or 1)) as ex:
    fail += [x for x in ex.map(judge, rejects) if x]

# The oracle's case outcome (hooks.case_outcome / split_outcome): sanitizer UB
# decides and shows every build's outcome in a note that is never compared; a
# disagreement without a UB report is MODES; agreement is the common outcome.
sys.path.insert(0, os.path.join(C_DIR, "Conformance", "oracle"))
import hooks  # noqa: E402
for per, line, compared in [
    ({"O0": "CRASH SIGFPE", "O2": "OK -5", "san": "EXC ub"},
     "EXC ub [O0=CRASH SIGFPE|O2=OK -5|san=EXC ub]", "EXC ub"),
    ({"O0": "EXC ub", "O2": "EXC ub", "san": "EXC ub"}, "EXC ub [O0=EXC ub|O2=EXC ub|san=EXC ub]", "EXC ub"),
    ({"O0": "OK 7", "O2": "OK 7", "san": "OK 7"}, "OK 7", "OK 7"),
    ({"O0": "EXC abort", "O2": "EXC abort", "san": "EXC abort"}, "EXC abort", "EXC abort"),
    ({"O0": "OK 7", "O2": "OK 8", "san": "OK 7"}, "MODES O0=OK 7|O2=OK 8|san=OK 7", None),
    ({"O0": "OK 7", "O2": "OK 7", "san": "CRASH SIGSEGV"}, "MODES O0=OK 7|O2=OK 7|san=CRASH SIGSEGV", None),
]:
    got = hooks.case_outcome(per)
    if got != line:
        fail.append(f"case_outcome({per}) = {got!r}, want {line!r}")
    elif hooks.split_outcome(got) != ((compared, line[8:-1]) if compared == "EXC ub" else (line, None)):
        fail.append(f"split_outcome({got!r}) = {hooks.split_outcome(got)!r}")
for line in ("OK 7", "EXC ub", "EXC ub []", "MODES O0=EXC ub [x]|O2=OK 1|san=OK 1", "EXC abort [O0=OK 1]"):
    if hooks.split_outcome(line) != (line, None):
        fail.append(f"split_outcome({line!r}) splits a line that is not EXC ub [O0=..]")

# A compiler that is not the pin: exit 1, never 3.
with tempfile.TemporaryDirectory() as d:
    fake = os.path.join(d, "clang")
    open(fake, "w").write("#!/bin/sh\necho 'clang version 20.1.0 (fake)'\n")
    os.chmod(fake, 0o755)
    hw = os.path.join(C_DIR, "Conformance", "handwritten", "ints.c")
    r = subprocess.run([sys.executable, FRONTEND, "--src", hw, "--module", "T"], capture_output=True, text=True,
                       env={**os.environ, "LEANSEM_C": fake})
    if r.returncode != 1 or "toolchain not the pin" not in r.stderr:
        fail.append(f"a wrong compiler gave rc={r.returncode} {r.stderr.strip()[-200:]}")

for f in fail:
    print("features_test:", f, file=sys.stderr)
print(f"features_test: {sum(sizes.values())} kinds of the pinned clang ({sizes}), {len(rows)} FEATURES.md rows "
      f"+ 1 attribute group, {len(rejects)} rejection programs, {len(fail)} failures")
sys.exit(1 if fail else 0)
