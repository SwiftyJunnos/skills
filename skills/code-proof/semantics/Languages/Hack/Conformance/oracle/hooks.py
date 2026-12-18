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

"""Hack's plug-in for `tools/langdriver.py`, `tools/langmutate.py` and `lang_gates`
in `ci/check.sh` (interface: `tools/README.md`, "Language plug-ins").

The oracle is the pinned HHVM (`Languages/Hack/oracle.toml`; `$LEANSEM_HHVM`,
checked by its sha1 on every run), interpreter only: `hhvm --no-config -c
Languages/Hack/oracle.ini -vEval.Jit=0 FILE`, with exactly `oracle.toml`'s
environment. Each case runs in its own process (timeout CASE_TIMEOUT s): the
program is copied into a fresh directory with a harness appended (`harness`
below): an entry point `lhl_main` that calls the case's function on its
arguments, written as Hack literals, inside `try`, and prints `OK <value>` or
`EXC <class>` (`get_class`) with its own renderer `lhl_render`. The harness's
names start with `lhl_`, a prefix the frontend reserves; it calls only
builtins, which a Hack program cannot redeclare (the typechecker and HHVM
reject a second definition). Anything else HHVM prints (a fatal error such as a
stack overflow, or a notice) makes the case `FATAL <first line>`, which the
interpreter never produces: a divergence, never dropped.

Case arguments are JSON values: integers in int64, `true`/`false`, `null`,
arrays of integers (a `vec<int>`). The Lean side runs `Hack.run T.program FUEL
STEPS func [args]` (which checks the arguments against the parameter types, as HHVM
does) and renders it with `tools/Harness/Hack.lean`.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "..", "tools"))
import results  # noqa: E402
sys.path.insert(0, os.path.join(HERE, "..", "..", "Frontend"))
import hacktool  # noqa: E402

FUEL = 100000
STEPS = 5_000_000   # the interpreter's work budget (README, Limits)
CASE_TIMEOUT = 20
INT_MIN, INT_MAX = -(2 ** 63), 2 ** 63 - 1
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*", re.ASCII)

COMMENT = "//"
EXT = ".hack"
ORACLE_NAME = "hhvm"
FRONTEND = "Languages/Hack/Frontend/hack2lhl.py"   # relative to the repository

# Mutation testing (`tools/langmutate.py`).
BUILD_TARGETS = ["Hack.Semantics.Interp", "Harness.Hack"]
COPY = ["Core", "Proofs", "Languages", "tools", "lakefile.toml", "lake-manifest.json",
        "lean-toolchain", "Core.lean", "Proofs.lean"]
MUTANT_LEAN_TIMEOUT = 60

# The gates (`lang_gates` in `ci/check.sh`).
UNIT_TARGETS = ["HackTests", "Harness.Hack"]
GEN_DEV: list[tuple[int, int]] = []   # no generator yet (README, Gaps)

HARNESS = r"""
function lhl_render(mixed $lhl_v): string {
  if ($lhl_v is int) { return (string)$lhl_v; }
  if ($lhl_v is bool) { return $lhl_v ? 'true' : 'false'; }
  if ($lhl_v === null) { return 'null'; }
  if ($lhl_v is vec<_>) {
    $lhl_p = vec[];
    foreach ($lhl_v as $lhl_x) { $lhl_p[] = lhl_render($lhl_x); }
    return '[' . \implode(',', $lhl_p) . ']';
  }
  return 'UNRENDERABLE';
}
<<__EntryPoint>>
function lhl_main(): void {
  try {
    $lhl_r = lhl_call();
  } catch (\Throwable $lhl_e) {
    echo "LHL-OUTCOME EXC " . \get_class($lhl_e) . "\n";
    return;
  }
  echo "LHL-OUTCOME OK " . lhl_render($lhl_r) . "\n";
}
"""


def hack_lit(v: object) -> str:
    if isinstance(v, bool):
        return "true" if v else "false"
    if v is None:
        return "null"
    if isinstance(v, int) and INT_MIN <= v <= INT_MAX:
        return "\\PHP_INT_MIN" if v == INT_MIN else str(v)
    if isinstance(v, list) and all(isinstance(x, int) and not isinstance(x, bool) for x in v):
        return "vec[" + ", ".join(hack_lit(x) for x in v) + "]"
    raise ValueError(f"case argument outside the slice: {v!r}")


def lean_val(v: object) -> str:
    if isinstance(v, bool):
        return f"(.bool {'true' if v else 'false'})"
    if v is None:
        return ".null"
    if isinstance(v, int) and INT_MIN <= v <= INT_MAX:
        return f"(.int ({v}))"
    if isinstance(v, list) and all(isinstance(x, int) and not isinstance(x, bool) for x in v):
        return "(.vec [" + ", ".join(lean_val(x) for x in v) + "])"
    raise ValueError(f"case argument outside the slice: {v!r}")


def check_func(func: str) -> None:
    if not NAME.fullmatch(func) or func.lower().startswith("lhl_"):
        raise ValueError(f"function name outside the slice: {func!r}")


def oracle_identity() -> list[object]:
    """The HHVM binary (its sha1, checked against the pin), its version report,
    the pin, the ini, this harness (the hooks file, hashed by the driver) and the
    oracle's environment."""
    hacktool.hhvm()
    return [hacktool.PIN["binary_sha1"], hacktool.version(), results.file_hash(hacktool.PIN_FILE),
            results.file_hash(hacktool.INI), results.file_hash(os.path.join(HERE, "..", "..", "Frontend", "hacktool.py")),
            sorted(hacktool.oracle_env().items())]


def frontend_identity(frontend: str) -> list[object]:
    """The frontend's sources, the shared toolchain module, the pin (which names
    the parser and typechecker by path and sha1) and the ini."""
    fe = os.path.dirname(os.path.realpath(frontend))
    files = [os.path.realpath(frontend), os.path.join(fe, "hacktool.py"),
             os.path.join(fe, "..", "oracle.toml"), os.path.join(fe, "..", "oracle.ini")]
    return [[os.path.basename(p), results.file_hash(p)] for p in files] + \
        [hacktool.PIN["hh_parse_sha1"], hacktool.PIN["hh_server_sha1"]]


def translate(path: str, frontend: str) -> dict:
    t = subprocess.run([sys.executable, frontend, "--src", path, "--module", "T"],
                       capture_output=True, text=True)
    return {"rc": t.returncode, "stdout": t.stdout, "stderr": t.stderr}


def run_case(src: str, func: str, args: list) -> str:
    check_func(func)
    call = f"function lhl_call(): mixed {{ return {func}({', '.join(hack_lit(a) for a in args)}); }}\n"
    with tempfile.TemporaryDirectory(prefix="lhl-hack-") as d:
        prog = os.path.join(d, "prog.hack")
        with open(prog, "w") as w:
            w.write(src.rstrip("\n") + "\n" + HARNESS + call)
        try:
            r = subprocess.run(hacktool.hhvm_cmd(prog), capture_output=True, text=True,
                               timeout=CASE_TIMEOUT, env=hacktool.oracle_env(), cwd=d)
        except subprocess.TimeoutExpired:
            return "TIMEOUT"
    lines = (r.stdout + r.stderr).splitlines()
    if r.returncode == 0 and len(lines) == 1 and lines[0].startswith("LHL-OUTCOME "):
        return lines[0].removeprefix("LHL-OUTCOME ")
    first = next((l.strip() for l in lines if l.strip()), f"exit {r.returncode}")
    return "FATAL " + first.replace(d, "")[:200]


def run_oracle(path: str, cases: list) -> list[str] | None:
    for func, args in cases:
        check_func(func)
        for a in args:
            lean_val(a)
    src = open(path).read()
    return [run_case(src, f, a) for f, a in cases]


def lean_prepare(translation: str) -> str:
    # The translation raises maxRecDepth before its definitions (hack2lhl.py).
    return translation.replace("import Hack.Semantics.Interp",
                               "import Hack.Semantics.Interp\nimport Harness.Hack", 1)


def lean_case(func: str, args: list) -> str:
    check_func(func)
    a = ", ".join(lean_val(x) for x in args)
    return f'#eval IO.println (Harness.Hack.outcome (Hack.run T.program {FUEL} {STEPS} "{func}" [{a}]))'


def undecided(oracle: str, lean: str) -> bool:
    """Lean `FUEL` against an oracle `TIMEOUT`; Lean `RESOURCE` (a vec beyond
    `seqLimit`) against a value or a fatal error (HHVM's memory limit decides)."""
    return (lean == "FUEL" and oracle == "TIMEOUT") or \
        (lean == "RESOURCE" and (oracle.startswith("OK ") or oracle.startswith("FATAL ")))


def smoke_case() -> tuple[str, list, str]:
    return ("use namespace HH\\Lib\\Vec;\n\nfunction f(vec<int> $xs): (vec<int>, int) {\n"
            "  return tuple(Vec\\slice($xs, 1), \\PHP_INT_MAX + 1);\n}\n",
            [("f", [[1, 2]])], "OK [[2],-9223372036854775808]")


def oracle_description() -> str:
    return hacktool.version() + " (interpreter)"
