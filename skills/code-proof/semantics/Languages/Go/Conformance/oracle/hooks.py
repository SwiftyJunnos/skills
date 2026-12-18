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

"""Go's plug-in for `tools/langdriver.py`, `tools/langmutate.py` and `lang_gates`
in `ci/check.sh` (interface: `tools/README.md`, "Language plug-ins").

The oracle is `oracle.py` next to this file: the program compiled by the pinned
gc (`Languages/Go/oracle.toml`; `$LEANSEM_GO`) with the harness `lhlmain.go`,
one process per case, in exactly `oracle.toml`'s environment. Case arguments are
JSON values read at the parameter types of the called function: an integer for
`int`, `true`/`false` for `bool`, an array of integers for `[]int`. The Lean side
runs `Go.run T.program FUEL func [args]` and renders it with
`tools/Harness/Go.lean`.
"""

from __future__ import annotations

import glob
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
import gotool  # noqa: E402

GO_DIR = os.path.dirname(os.path.dirname(HERE))
ORACLE = os.path.join(HERE, "oracle.py")
# A step budget for the whole run (Semantics/Interp.lean, `tick`; README,
# "Limits"): about 100000 iterations of a simple loop; an endless loop spends it
# in about 3 s.
FUEL = 2000000

COMMENT = "//"
EXT = ".go"
ORACLE_NAME = "gc"
FRONTEND = "Languages/Go/Frontend/gotolhl.py"   # relative to the repository

# Mutation testing (`tools/langmutate.py`).
BUILD_TARGETS = ["Go.Semantics.Interp", "Harness.Go"]
COPY = ["Core", "Proofs", "Languages", "tools", "lakefile.toml", "lake-manifest.json",
        "lean-toolchain", "Core.lean", "Proofs.lean"]
MUTANT_LEAN_TIMEOUT = 60

# The gates (`lang_gates` in `ci/check.sh`).
UNIT_TARGETS = ["GoTests", "Harness.Go"]
GEN_DEV: list[tuple[int, int]] = []   # no generator yet (README, Gaps)


def oracle_identity() -> list[object]:
    """The toolchain as it reports itself, its pin, the oracle and harness
    sources (`lhlfuncs/` included), the toolchain helper and the oracle's environment."""
    return [gotool.version(), results.file_hash(gotool.PIN_FILE), results.file_hash(ORACLE),
            results.file_hash(os.path.join(HERE, "lhlmain.go")),
            *[results.file_hash(p) for p in sorted(glob.glob(os.path.join(HERE, "lhlfuncs", "*")))],
            results.file_hash(os.path.join(GO_DIR, "Frontend", "gotool.py")),
            sorted(gotool.run_env().items())]


def frontend_identity(frontend: str) -> list[object]:
    """The frontend script, the toolchain helper, the analyser's sources, the
    pin and the toolchain (its go/parser and go/types)."""
    fe = os.path.dirname(os.path.realpath(frontend))
    files = [os.path.realpath(frontend), os.path.join(fe, "gotool.py"),
             *sorted(glob.glob(os.path.join(fe, "gotolhl", "*"))), os.path.join(fe, "..", "oracle.toml")]
    return [[os.path.basename(p), results.file_hash(p)] for p in files] + [gotool.version()]


def translate(path: str, frontend: str) -> dict:
    t = subprocess.run([sys.executable, frontend, "--src", path, "--module", "T"],
                       capture_output=True, text=True)
    return {"rc": t.returncode, "stdout": t.stdout, "stderr": t.stderr}


def run_oracle(path: str, cases: list) -> list[str] | None:
    for _, args in cases:
        for a in args:
            lean_val(a)  # the same argument check as the Lean side, before either runs
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as w:
        json.dump(cases, w)
        drv = w.name
    try:
        r = subprocess.run([sys.executable, ORACLE, path, drv], capture_output=True, text=True,
                           timeout=120 + 12 * len(cases))
    except subprocess.TimeoutExpired:
        return None
    finally:
        os.unlink(drv)
    if r.returncode != 0:
        raise RuntimeError(f"oracle failed: {r.stderr}")
    return r.stdout.splitlines()


INT_MIN, INT_MAX = -(2 ** 63), 2 ** 63 - 1


def is_int(x: object) -> bool:
    """A JSON integer in `int`'s range on the pinned target: anything else is
    not a Go `int` and never reaches either side as a different value."""
    return isinstance(x, int) and not isinstance(x, bool) and INT_MIN <= x <= INT_MAX


def lean_val(v: object) -> str:
    if isinstance(v, bool):
        return f"(.bool {'true' if v else 'false'})"
    if is_int(v):
        return f"(.int ({v}))"
    if isinstance(v, list) and all(is_int(x) for x in v):
        return "(Go.ints [" + ", ".join(f"({x})" for x in v) + "])"
    raise ValueError(f"case argument outside the slice: {v!r}")


def lean_prepare(translation: str) -> str:
    return translation.replace("import Go.Semantics.Interp",
                               "import Go.Semantics.Interp\nimport Harness.Go", 1) + \
        "\nset_option maxRecDepth 100000"


def lean_case(func: str, args: list) -> str:
    if not re.fullmatch(r"[A-Za-z_]\w*", func):
        raise ValueError(f"function name outside the slice: {func!r}")
    a = ", ".join(lean_val(x) for x in args)
    return f'#eval IO.println (Harness.Go.outcome (Go.run T.program {FUEL} "{func}" [{a}]))'


def undecided(oracle: str, lean: str) -> bool:
    """Lean `FUEL` against an oracle `TIMEOUT`; Lean `RESOURCE` (a slice beyond
    `seqLimit`) against a value or a fatal runtime error (out of memory under
    the oracle's address-space cap): the machine decides between them."""
    return (lean == "FUEL" and oracle == "TIMEOUT") or \
        (lean == "RESOURCE" and (oracle.startswith("OK ") or oracle.startswith("FATAL ")))


def smoke_case() -> tuple[str, list, str]:
    return ("package main\n\nfunc f(xs []int) ([]int, int) {\n\treturn xs[1:], 9223372036854775807 + len(xs)\n}\n",
            [("f", [[1, 2]])], "OK ([2],-9223372036854775807)")


def oracle_description() -> str:
    return gotool.version()
