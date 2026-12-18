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

"""Check the Cpp frontend's classification and rejections:
- the AST inventory is read by program from the pinned clang++'s headers and has
  the sizes of the pinned clang++ 21.1.0;
- every kind has a verdict, and every rejected kind a reason;
- Frontend/FEATURES.md contains exactly kinds.markdown() between its markers;
- the frontend's own dispatch tables agree with the classification;
- every Conformance/reject/*.cpp is rejected (exit 3, one REJECT line) for its
  // expect-reject: reason, word-bounded;
- the case runner's argument-conversion fuel (Cpp.typeFuel) is at least
  cpp2lhl.MAX_TYPE_DEPTH;
- a case function with an anonymous enum parameter is refused by the harness;
- a template specialization is called by its key (bool and edge integer
  arguments read at the parameter type);
- the oracle's case outcome (hooks.case_outcome, split_outcome) behaves as
  specified;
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
CPP_DIR = os.path.dirname(HERE)
FRONTEND = os.path.join(CPP_DIR, "Frontend", "cpp2lhl.py")
sys.path.insert(0, os.path.join(CPP_DIR, "Frontend"))
import cpp2lhl  # noqa: E402
import kinds  # noqa: E402
import toolchain  # noqa: E402

PINNED_SIZES = {"stmt": 256, "decl": 90, "type": 59, "comment": 12, "cast": 69, "binop": 33, "unop": 14,
                "attr": 443}

fail: list[str] = []
toolchain.check()
inv = kinds.inventory()
sizes = {k: len(v) for k, v in inv.items()}
if sizes != PINNED_SIZES:
    fail.append(f"inventory sizes {sizes}, not the pinned clang++'s {PINNED_SIZES}")
rows = kinds.table()
for cat, k, v, r in rows:
    if v not in (kinds.HANDLED, kinds.IGNORED, kinds.REJECTED):
        fail.append(f"{cat} {k}: unknown verdict {v}")
    if v == kinds.REJECTED and not r:
        fail.append(f"{cat} {k}: unclassified (rejected without a reason)")
    if v == kinds.HANDLED and r:
        fail.append(f"{cat} {k}: handled with a reason")

names = {c: {x[0] if isinstance(x, tuple) else x for x in inv[c]} for c in inv}
for cat, table in (("stmt", kinds.STMT_HANDLED), ("decl", kinds.DECL_HANDLED), ("type", kinds.TYPE_HANDLED),
                   ("cast", kinds.CAST_HANDLED), ("binop", kinds.BINOP_HANDLED), ("unop", kinds.UNOP_HANDLED),
                   ("binop", set(kinds.BINOP_REJECTED)), ("unop", set(kinds.UNOP_REJECTED))):
    for k in sorted(table - names[cat]):
        fail.append(f"kinds.py names {cat} {k}, which the pinned clang++ does not have")

if cpp2lhl.DISPATCHED != kinds.STMT_HANDLED:
    fail.append(f"cpp2lhl dispatch vs kinds.STMT_HANDLED: only dispatched {sorted(cpp2lhl.DISPATCHED - kinds.STMT_HANDLED)}, "
                f"only handled {sorted(kinds.STMT_HANDLED - cpp2lhl.DISPATCHED)}")
spell = dict(inv["binop"])
handled_spellings = {spell[k] for k in kinds.BINOP_HANDLED}
frontend_spellings = set(cpp2lhl.ARITH) | set(cpp2lhl.CMP) | set(cpp2lhl.COMPOUND_OPS) | {"&&", "||", "="}
if handled_spellings != frontend_spellings:
    fail.append(f"binary operators: kinds.py handles {sorted(handled_spellings)}, cpp2lhl translates {sorted(frontend_spellings)}")

doc = open(os.path.join(CPP_DIR, "Frontend", "FEATURES.md")).read()
m = re.search(r"<!-- generated: kinds\.py --markdown -->\n(.*?)\n<!-- end generated -->", doc, re.S)
if not m:
    fail.append("FEATURES.md has no generated table between its markers")
elif m.group(1).strip() != kinds.markdown().strip():
    fail.append("FEATURES.md's table is not kinds.markdown() (regenerate: python3 Languages/Cpp/Frontend/kinds.py --markdown)")

m = re.search(r"^def typeFuel : Nat := (\d+)$", open(os.path.join(CPP_DIR, "Semantics", "Run.lean")).read(), re.M)
if not m:
    fail.append("Semantics/Run.lean has no `def typeFuel : Nat := <n>`")
elif int(m.group(1)) < cpp2lhl.MAX_TYPE_DEPTH:
    fail.append(f"Cpp.typeFuel {m.group(1)} < cpp2lhl.MAX_TYPE_DEPTH {cpp2lhl.MAX_TYPE_DEPTH}")

rejects = sorted(glob.glob(os.path.join(CPP_DIR, "Conformance", "reject", "*.cpp")))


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

sys.path.insert(0, os.path.join(CPP_DIR, "Conformance", "oracle"))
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

overloads_cpp = os.path.join(CPP_DIR, "Conformance", "handwritten", "overloads.cpp")
if os.path.exists(overloads_cpp):
    got = hooks.run_oracle(overloads_cpp, [("combine(i32,i32)", [2, 3]), ("combine(i64,i64)", [2, 3]),
                                           ("ns::tag(bool)", [True])])
    if got != ["OK 5", "OK 6", "OK 200"]:
        fail.append(f"run_oracle on mangled overload keys gave {got!r}, want ['OK 5', 'OK 6', 'OK 200']")
    sigs = hooks.signatures(overloads_cpp)
    text = open(overloads_cpp, newline="").read()
    try:
        hooks.harness(text, sigs, [("combine", [2, 3])])
        fail.append("harness accepted bare overloaded name 'combine'")
    except ValueError as e:
        if "overloaded" not in str(e):
            fail.append(f"harness error for bare overloaded name did not mention 'overloaded': {e}")

# A specialization's key and C++ name carry its value arguments at the parameter's
# type (`true`, an unsigned maximum, a signed minimum), so the harness calls it.
tvals_cpp = os.path.join(CPP_DIR, "Conformance", "handwritten", "template_values.cpp")
if os.path.exists(tvals_cpp):
    want = {("flip<true>", (5,)): "OK -5", ("flip<false>", (5,)): "OK 5",
            ("both<true,false>", (7,)): "OK 14", ("add_u32<4294967295>", (1,)): "OK 0",
            ("add_i64<-9223372036854775808>", (1,)): "OK -9223372036854775807",
            ("add_u64<18446744073709551615>", (2,)): "OK 1"}
    got = hooks.run_oracle(tvals_cpp, [(k, list(a)) for k, a in want])
    if got != list(want.values()):
        fail.append(f"run_oracle on template specialization keys gave {got!r}, want {list(want.values())!r}")

# An anonymous enum has no C++ name the harness could declare a case argument with
# (`$enumN` is the frontend's, `(unnamed enum at ...)` clang's), and the oracle's
# enum table has no values for it: a case function taking one is refused.
with tempfile.TemporaryDirectory() as d:
    anon_cpp = os.path.join(d, "anon.cpp")
    open(anon_cpp, "w").write("#include <cstdint>\nenum { Lo, Mid, Hi };\ntemplate <typename T>\n"
                              "int32_t f(T x) { return x; }\n"
                              "int32_t w(int32_t x) { int32_t a = f(Hi); return a + x; }\n")
    sigs = hooks.signatures(anon_cpp)
    anon = [k for k in sigs["funcs"] if k.startswith("f<")]
    if anon != ["f<$enum0>"]:
        fail.append(f"anonymous enum specialization keys {anon!r}, want ['f<$enum0>']")
    else:
        try:
            hooks.harness(open(anon_cpp).read(), sigs, [(anon[0], [7])])
            fail.append("harness accepted a case argument of an anonymous enum type")
        except ValueError as e:
            if "anonymous enum" not in str(e):
                fail.append(f"harness error for an anonymous enum parameter: {e}")
        hooks.harness(open(anon_cpp).read(), sigs, [("w", [1])])

with tempfile.TemporaryDirectory() as d:
    fake = os.path.join(d, "clang++")
    open(fake, "w").write("#!/bin/sh\necho 'clang version 20.1.0 (fake)'\n")
    os.chmod(fake, 0o755)
    hw_files = sorted(glob.glob(os.path.join(CPP_DIR, "Conformance", "handwritten", "*.cpp")))
    if hw_files:
        r = subprocess.run([sys.executable, FRONTEND, "--src", hw_files[0], "--module", "T"],
                           capture_output=True, text=True, env={**os.environ, "LEANSEM_CPP": fake})
        if r.returncode != 1 or "toolchain not the pin" not in r.stderr:
            fail.append(f"a wrong compiler gave rc={r.returncode} {r.stderr.strip()[-200:]}")

for f in fail:
    print("features_test:", f, file=sys.stderr)
print(f"features_test: {sum(sizes.values())} kinds of the pinned clang++ ({sizes}), {len(rows)} FEATURES.md rows "
      f"+ 1 attribute group, {len(rejects)} rejection programs, {len(fail)} failures")
sys.exit(1 if fail else 0)
