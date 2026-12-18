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

"""C#'s plug-in for `tools/langdriver.py`, `tools/langmutate.py` and `lang_gates`
in `ci/check.sh` (interface: `tools/README.md`, "Language plug-ins").

The oracle is `oracle.py` next to this file: the program compiled by the pinned
csc (`Languages/CSharp/oracle.toml`; `$LEANSEM_DOTNET`) into a library, each case
run in its own process by the harness `Harness/Harness.cs`, in exactly
`oracle.toml`'s environment. Case arguments are JSON values read at the
parameter types of the called method: an integer for `int`/`long` (in range),
`true`/`false` for `bool`, an integer or `null` for `int?`/`long?`, an array of
integers for `List<long>` (a new list). The Lean side runs
`CSharp.run T.program FUEL method [args]` (which checks the arguments against
the parameter types as well) and renders it with `tools/Harness/CSharp.lean`.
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
import cstool  # noqa: E402

CS_DIR = os.path.dirname(os.path.dirname(HERE))
ORACLE = os.path.join(HERE, "oracle.py")
FUEL = 100000

COMMENT = "//"
EXT = ".cs"
ORACLE_NAME = "dotnet"
FRONTEND = "Languages/CSharp/Frontend/cs2lhl.py"   # relative to the repository

# Mutation testing (`tools/langmutate.py`).
BUILD_TARGETS = ["CSharp.Semantics.Interp", "Harness.CSharp"]
COPY = ["Core", "Proofs", "Languages", "tools", "lakefile.toml", "lake-manifest.json",
        "lean-toolchain", "Core.lean", "Proofs.lean"]
MUTANT_LEAN_TIMEOUT = 60

# The gates (`lang_gates` in `ci/check.sh`).
UNIT_TARGETS = ["CSharpTests", "Harness.CSharp"]
GEN_DEV: list[tuple[int, int]] = []   # no generator yet (README, Gaps)


def _harness_files() -> list[str]:
    return sorted(glob.glob(os.path.join(HERE, "Harness", "*.cs")))


def oracle_identity() -> list[object]:
    """The toolchain as it reports itself, its pin, the oracle, the harness and
    toolchain helper sources, the reference pack, and the oracle's environment."""
    return [cstool.version(), results.file_hash(cstool.PIN_FILE), results.file_hash(ORACLE),
            [[os.path.basename(p), results.file_hash(p)] for p in _harness_files()],
            results.file_hash(os.path.join(CS_DIR, "Frontend", "cstool.py")),
            [os.path.basename(p) for p in cstool.references()],
            sorted(cstool.env().items())]


def frontend_identity(frontend: str) -> list[object]:
    """The frontend script, the toolchain helper, the analyser's sources, the pin
    and the toolchain (its Roslyn)."""
    fe = os.path.dirname(os.path.realpath(frontend))
    files = [os.path.realpath(frontend), os.path.join(fe, "cstool.py"),
             *sorted(glob.glob(os.path.join(fe, "cs2lhl", "*.cs"))), os.path.join(fe, "..", "oracle.toml")]
    return [[os.path.basename(p), results.file_hash(p)] for p in files] + [cstool.version()]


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


LONG_MIN, LONG_MAX = -(2 ** 63), 2 ** 63 - 1


def is_long(x: object) -> bool:
    """A JSON integer in `long`'s range: anything else reaches neither side
    (an `int` parameter's narrower range is checked by both, `Ty.admits` and the
    harness, and a mismatch is an error, never an outcome)."""
    return isinstance(x, int) and not isinstance(x, bool) and LONG_MIN <= x <= LONG_MAX


def lean_val(v: object) -> str:
    if isinstance(v, bool):
        return f"(.bool {'true' if v else 'false'})"
    if v is None:
        return ".null"
    if is_long(v):
        return f"(.int ({v}))"
    if isinstance(v, list) and all(is_long(x) for x in v):
        return "(.list [" + ", ".join(f"({x})" for x in v) + "])"
    raise ValueError(f"case argument outside the slice: {v!r}")


def lean_prepare(translation: str) -> str:
    # The translation raises maxRecDepth before its definitions (cs2lhl.py).
    return translation.replace("import CSharp.Semantics.Interp",
                               "import CSharp.Semantics.Interp\nimport Harness.CSharp", 1)


def lean_case(func: str, args: list) -> str:
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", func, re.ASCII):
        raise ValueError(f"method name outside the slice: {func!r}")
    a = ", ".join(lean_val(x) for x in args)
    return f'#eval IO.println (Harness.CSharp.outcome (CSharp.run T.program {FUEL} "{func}" [{a}]))'


def undecided(oracle: str, lean: str) -> bool:
    """Lean `FUEL` against an oracle `TIMEOUT`; Lean `RESOURCE` (a list beyond
    `seqLimit`) against a value or an `OutOfMemoryException` under the oracle's
    4 GiB GC heap limit: the machine decides between them."""
    return (lean == "FUEL" and oracle == "TIMEOUT") or \
        (lean == "RESOURCE" and (oracle.startswith("OK ") or oracle == "EXC OutOfMemoryException"))


def smoke_case() -> tuple[str, list, str]:
    return ("using System.Collections.Generic;\n\nstatic class P {\n"
            "    static (List<long>, long?) F(List<long> xs) {\n"
            "        return (xs.GetRange(1, xs.Count - 1), long.MaxValue + xs.Count);\n    }\n}\n",
            [("F", [[1, 2]])], "OK ([2],-9223372036854775807)")


def oracle_description() -> str:
    return cstool.version()
