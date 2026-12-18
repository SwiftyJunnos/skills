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

"""The Hack frontend's classification is complete and consistent (run by
`lang_gates` in `ci/check.sh`; exit 0 only if all hold):

- every AST kind of the pinned hh_parse (`hh_parse --schema`, "AST",
  `type_name`, read by program) is in `hack2lhl.NODES`, and nothing else is;
  every rejected kind has a reason;
- every token kind and trivia kind of the schema is listed in `FEATURES.md`
  with its verdict, which agrees with `hack2lhl.TOKENS_HANDLED` /
  `TRIVIA_HANDLED`, and those name only kinds of the schema;
- `Frontend/FEATURES.md` lists exactly the AST kinds, each with the verdict of
  `NODES`;
- every `Conformance/reject/*.hack` is rejected (exit 3) for its
  `// expect-reject:` reason;
- a pinned tool that runs and gives no verdict is a rejection naming the tool
  (exit 3, `REJECT <tool> failed: <reason>`): each of hh_parse, hhvm -l and
  hh_server, made to time out, die by a signal, exit nonzero without a verdict
  or (hh_parse) print what is not JSON, injected at the subprocess boundary
  with the pin checks real; and one real hh_parse timeout (a slow parse under a
  1 s TIMEOUT); the same faults for the builtin-name list (`hhvm builtins`).
  A toolchain not the pin stays a named error (exit 1).
Standard library only (plus the pinned hh_parse the frontend runs)."""

from __future__ import annotations

import glob
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
HACK = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(HACK, "Frontend"))
import hack2lhl  # noqa: E402
import hacktool  # noqa: E402

fail: list[str] = []
schema = hacktool.schema()
ast = {a["type_name"] for a in schema["AST"]}
tokens = {t["token_kind"] for t in schema["tokens"]}
trivia = {t["trivia_kind_name"] for t in schema["trivia"]}
if set(hack2lhl.NODES) != ast:
    fail.append(f"NODES vs schema: missing {sorted(ast - set(hack2lhl.NODES))}, "
                f"extra {sorted(set(hack2lhl.NODES) - ast)}")
for k, v in hack2lhl.NODES.items():
    if v == "rejected" and not hack2lhl.REJECT_REASON.get(k):
        fail.append(f"rejected {k} without a reason")
if not hack2lhl.TOKENS_HANDLED <= tokens:
    fail.append(f"TOKENS_HANDLED not in the schema: {sorted(hack2lhl.TOKENS_HANDLED - tokens)}")
if not hack2lhl.TRIVIA_HANDLED <= trivia:
    fail.append(f"TRIVIA_HANDLED not in the schema: {sorted(hack2lhl.TRIVIA_HANDLED - trivia)}")

doc = open(os.path.join(HACK, "Frontend", "FEATURES.md")).read()
table = dict(re.findall(r"^\| `(\w+)` \| (\w+) \|", doc, re.M))
if table != hack2lhl.NODES:
    diff = {k for k in set(table) | set(hack2lhl.NODES) if table.get(k) != hack2lhl.NODES.get(k)}
    fail.append(f"FEATURES.md AST table disagrees with NODES on {sorted(diff)}")
tok_table = dict(re.findall(r"^\| token `(\w+)` \| (\w+) \|", doc, re.M))
want = {t: ("handled" if t in hack2lhl.TOKENS_HANDLED else "rejected") for t in tokens}
if tok_table != want:
    diff = {k for k in set(tok_table) | set(want) if tok_table.get(k) != want.get(k)}
    fail.append(f"FEATURES.md token table disagrees on {sorted(diff)}")
triv_table = dict(re.findall(r"^\| trivia `(\w+)` \| (\w+) \|", doc, re.M))
want = {t: ("handled" if t in hack2lhl.TRIVIA_HANDLED else "rejected") for t in trivia}
if triv_table != want:
    fail.append(f"FEATURES.md trivia table disagrees: {sorted(set(triv_table) ^ set(want))}")

rejects = sorted(glob.glob(os.path.join(HACK, "Conformance", "reject", "*.hack")))
for p in rejects:
    w = re.match(r"// expect-reject: (.*)", open(p).read())
    if not w:
        fail.append(f"{p}: no // expect-reject line")
        continue
    r = subprocess.run([sys.executable, os.path.join(HACK, "Frontend", "hack2lhl.py"), "--src", p, "--module", "T"],
                       capture_output=True, text=True)
    reasons = re.findall(r"^REJECT (.*)$", r.stderr, re.M)
    pat = r"(?<!\w)" + re.escape(w.group(1).strip()) + r"(?!\w)"
    if r.returncode != 3 or len(reasons) != 1 or not re.search(pat, reasons[0]):
        fail.append(f"{p}: want rejection '{w.group(1)}', got rc={r.returncode} {r.stderr.strip()[-300:]}")

# ---- external tool failures (in-process: main() with subprocess.run replaced at
# the one tool it targets; the sha1 pin checks run for real).
import contextlib  # noqa: E402
import io  # noqa: E402
import tempfile  # noqa: E402

OK_PROG = os.path.join(HACK, "Conformance", "handwritten", "tuples.hack")
real_run = subprocess.run


def run_main(src: str) -> tuple[int, str]:
    err = io.StringIO()
    argv = sys.argv
    sys.argv = ["hack2lhl.py", "--src", src, "--module", "T"]
    try:
        with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
            hack2lhl.main()
        rc = 0
    except SystemExit as e:
        rc = e.code if isinstance(e.code, int) else 1
    except BaseException as e:  # a crash: exit 1 in the real process
        rc, _ = 1, err.write(f"CRASH {type(e).__name__}: {e}")
    finally:
        sys.argv = argv
    return rc, err.getvalue()


def is_tool(cmd, tool: str) -> bool:
    exe = os.path.basename(cmd[0])
    return {"hh_parse": exe == "hh_parse" and "--full-fidelity-json" in cmd,
            "hhvm -l": exe == "hhvm" and "-l" in cmd,
            "hh_server": exe == "hh_server"}[tool]


def timed_out(cmd):
    raise subprocess.TimeoutExpired(cmd, hacktool.TIMEOUT)


FAULTS = {
    "timeout": timed_out,
    "signal": lambda cmd: subprocess.CompletedProcess(cmd, -9, "", ""),
    "no verdict": lambda cmd: subprocess.CompletedProcess(cmd, 2, "", "internal error"),
    "not json": lambda cmd: subprocess.CompletedProcess(cmd, 0, "{trunc", ""),
}
tool_cases = 0
for tool in ("hh_parse", "hhvm -l", "hh_server"):
    for fault, make in FAULTS.items():
        if fault == "not json" and tool != "hh_parse":
            continue

        def fake(cmd, *a, _t=tool, _m=make, **k):
            return _m(cmd) if is_tool(cmd, _t) else real_run(cmd, *a, **k)

        subprocess.run = fake
        try:
            rc, err = run_main(OK_PROG)
        finally:
            subprocess.run = real_run
        tool_cases += 1
        reasons = re.findall(r"^REJECT (.*)$", err, re.M)
        if rc != 3 or len(reasons) != 1 or not reasons[0].startswith(f"{tool} failed: "):
            fail.append(f"{tool} {fault}: want exit 3 'REJECT {tool} failed: ...', got rc={rc} {err.strip()[-300:]}")

# The builtin-name list (`hacktool.builtins`, read from the pinned HHVM): the
# same faults, uncached, are `REJECT hhvm builtins failed: ...`; the real list
# names `is_array` and `_` (the reproductions in DIVERGENCES.md).
with tempfile.TemporaryDirectory(prefix="lhl-hack-bi-") as d:
    saved_cache, hacktool.BUILTINS_CACHE = hacktool.BUILTINS_CACHE, d
    try:
        for fault, make in FAULTS.items():
            if fault == "not json":
                continue
            hacktool._builtins = None

            def fake(cmd, *a, _m=make, **k):
                return _m(cmd) if any(str(c).endswith("builtins.hack") for c in cmd) else real_run(cmd, *a, **k)

            subprocess.run = fake
            try:
                rc, err = run_main(OK_PROG)
            finally:
                subprocess.run = real_run
            tool_cases += 1
            reasons = re.findall(r"^REJECT (.*)$", err, re.M)
            if rc != 3 or len(reasons) != 1 or not reasons[0].startswith("hhvm builtins failed: "):
                fail.append(f"hhvm builtins {fault}: want exit 3 'REJECT hhvm builtins failed: ...', "
                            f"got rc={rc} {err.strip()[-300:]}")
        hacktool._builtins = None
        names = hacktool.builtins()
        tool_cases += 1
        if not {"is_array", "_", "invariant", "call_user_func"} <= names or "f" in names:
            fail.append(f"hacktool.builtins(): {len(names)} names, missing a known builtin or holding `f`")
    finally:
        hacktool.BUILTINS_CACHE = saved_cache
        hacktool._builtins = None

# A real timeout of the pinned parser: 6000 `(function )` take it about 10 s.
with tempfile.TemporaryDirectory(prefix="lhl-hack-ft-") as d:
    slow = os.path.join(d, "slow.hack")
    with open(slow, "w") as w:
        w.write("function f(int $a): int { return " + "(function ) " * 6000 + "1; }\n")
    saved, hacktool.TIMEOUT = hacktool.TIMEOUT, 1
    try:
        rc, err = run_main(slow)
    finally:
        hacktool.TIMEOUT = saved
    tool_cases += 1
    if rc != 3 or "REJECT hh_parse failed: no result within 1 s" not in err:
        fail.append(f"real hh_parse timeout: want exit 3 'hh_parse failed: no result', got rc={rc} {err.strip()[-300:]}")

# A toolchain not the pin is an error (exit 1) naming it, never a rejection.
saved_env = os.environ.get("LEANSEM_HHVM")
os.environ["LEANSEM_HHVM"] = sys.executable
try:
    rc, err = run_main(OK_PROG)
finally:
    if saved_env is None:
        del os.environ["LEANSEM_HHVM"]
    else:
        os.environ["LEANSEM_HHVM"] = saved_env
tool_cases += 1
if rc != 1 or "ERROR toolchain not the pin" not in err or "REJECT" in err:
    fail.append(f"wrong pin: want exit 1 'ERROR toolchain not the pin', got rc={rc} {err.strip()[-300:]}")

for f in fail:
    print("features_test:", f, file=sys.stderr)
print(f"features_test: {len(ast)} AST kinds, {len(tokens)} token kinds, {len(trivia)} trivia kinds "
      f"(schema {schema['version']}), {len(rejects)} rejection programs, {tool_cases} tool-failure "
      f"cases, {len(fail)} failures")
sys.exit(1 if fail else 0)
