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

"""Kotlin's plug-in for `tools/langdriver.py`, `tools/langmutate.py` and `lang_gates`
in `ci/check.sh` (interface: `tools/README.md`, "Language plug-ins").

The oracle is the pinned Kotlin compiler on the pinned JDK (`Languages/Kotlin/
oracle.toml`, checked by `Frontend/toolchain.py`), with exactly the environment of
`oracle.toml` (nothing inherited). Per program: the program is copied into a fresh
directory as `Prog.kt` (file facade class `ProgKt`) and compiled with the pinned
flags (`-language-version 2.4 -api-version 2.4 -jvm-target 25 -Xassertions=jvm`);
`Oracle.java` (package `lhl`) is compiled by the pinned `javac`; then each case runs
in its own JVM, `java -ea` with the pinned runtime classpath (`kotlin-stdlib.jar`,
`kotlin-test.jar`) and a timeout of `TIMEOUT` seconds (`TIMEOUT` on expiry). Case
arguments are JSON values converted by the called function's parameter types
(`Oracle.arg`); integers outside the parameter's range are refused on both sides.
The Lean side runs `Kotlin.run T.program FUEL func [args]` and renders it with
`tools/Harness/Kotlin.lean`.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
KOTLIN = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(KOTLIN, "..", "..", "tools"))
sys.path.insert(0, os.path.join(KOTLIN, "Frontend"))
import results  # noqa: E402
import toolchain  # noqa: E402

ORACLE = os.path.join(HERE, "Oracle.java")
FUEL = 10000000
TIMEOUT = 30

COMMENT = "//"
EXT = ".kt"
ORACLE_NAME = "kotlin"
FRONTEND = "Languages/Kotlin/Frontend/kt2lhl.py"   # relative to the repository

# Mutation testing (`tools/langmutate.py`).
BUILD_TARGETS = ["Kotlin.Semantics.Interp", "Harness.Kotlin"]
COPY = ["Core", "Proofs", "Languages", "tools", "lakefile.toml", "lake-manifest.json",
        "lean-toolchain", "Core.lean", "Proofs.lean"]
MUTANT_LEAN_TIMEOUT = 60


def oracle_identity() -> list[object]:
    """The toolchain (checked against the pin), the pin, the oracle, its
    environment, its flags and timeout."""
    return [*toolchain.identity(), results.file_hash(ORACLE), TIMEOUT]


def frontend_identity(frontend: str) -> list[object]:
    """The frontend's sources (the translator, the kind table, the toolchain
    module, the FIR dumper) and the pin (the compiler it runs)."""
    fdir = os.path.dirname(os.path.realpath(frontend))
    return [results.file_hash(os.path.realpath(frontend)),
            *(results.file_hash(os.path.join(fdir, f)) for f in ("kinds.py", "toolchain.py", "classfile.py", "FirDump.kt")),
            results.file_hash(os.path.join(fdir, "..", "oracle.toml"))]


def translate(path: str, frontend: str) -> dict:
    t = subprocess.run([sys.executable, frontend, "--src", path, "--module", "T"],
                       capture_output=True, text=True)
    return {"rc": t.returncode, "stdout": t.stdout, "stderr": t.stderr}


def check_arg(v: object) -> None:
    if isinstance(v, list):
        for x in v:
            if isinstance(x, bool) or not isinstance(x, int):
                raise ValueError(f"list argument element outside Long: {x!r}")
            if not -2 ** 63 <= x < 2 ** 63:
                raise ValueError(f"list argument element outside Long: {x}")
    elif isinstance(v, bool) or v is None:
        pass
    elif isinstance(v, int):
        if not -2 ** 63 <= v < 2 ** 63:
            raise ValueError(f"argument outside Long: {v}")
    else:
        raise ValueError(f"case argument outside the slice: {v!r}")


def javac(out: str, src: str) -> None:
    r = subprocess.run([toolchain.javac(), "--release", "25", "-proc:none", "-cp",
                        os.pathsep.join(toolchain.runtime_classpath()), "-d", out, src],
                       capture_output=True, text=True, env=toolchain.env())
    if r.returncode != 0:
        raise RuntimeError(f"javac failed on the oracle: {r.stderr}")


def run_oracle(path: str, cases: list) -> list[str] | None:
    toolchain.check()
    for _, args in cases:
        for a in args:
            check_arg(a)
    out = []
    with tempfile.TemporaryDirectory(prefix="lhl-kotlin-") as d:
        os.makedirs(os.path.join(d, "src"))
        prog = os.path.join(d, "src", "Prog.kt")
        shutil.copyfile(path, prog)
        r = toolchain.kotlinc(prog, os.path.join(d, "prog"))
        if r.returncode != 0:
            raise RuntimeError(f"kotlinc failed: {r.stderr[-3000:]}")
        javac(os.path.join(d, "oracle"), ORACLE)
        cp = os.pathsep.join([os.path.join(d, "oracle"), os.path.join(d, "prog"), *toolchain.runtime_classpath()])
        for f, args in cases:
            try:
                r = subprocess.run([toolchain.java(), *toolchain.PIN["runtime_flags"], "-cp", cp,
                                    "lhl.Oracle", "ProgKt", f, json.dumps(args)],
                                   capture_output=True, text=True, timeout=TIMEOUT, env=toolchain.env(), cwd=d)
            except subprocess.TimeoutExpired:
                out.append("TIMEOUT")
                continue
            lines = r.stdout.splitlines()
            if r.returncode != 0 or len(lines) != 1:
                raise RuntimeError(f"oracle failed on {f} {args}: rc={r.returncode} {r.stdout} {r.stderr}")
            out.append(lines[0])
    return out


def lean_arg(v: object) -> str:
    if v is None:
        return ".null"
    if isinstance(v, bool):
        return f"(.bool {'true' if v else 'false'})"
    if isinstance(v, int):
        return f"(.int ({v}))"
    if isinstance(v, list):
        return "(.list [" + ", ".join(f"({x})" for x in v) + "])"
    raise ValueError(f"case argument outside the slice: {v!r}")


def lean_prepare(translation: str) -> str:
    return translation.replace("import Kotlin.Semantics.Interp",
                               "import Kotlin.Semantics.Interp\nimport Harness.Kotlin", 1) + \
        "\nset_option maxRecDepth 100000"


def lean_case(func: str, args: list) -> str:
    for a in args:
        check_arg(a)
    a = ", ".join(lean_arg(x) for x in args)
    return f"#eval IO.println (Harness.Kotlin.outcome (Kotlin.run T.program {FUEL} {json.dumps(func)} [{a}]))"


def undecided(oracle: str, lean: str) -> bool:
    """`RESOURCE` (a list beyond `maxListLen`) against a value, an
    `OutOfMemoryError` or a timeout; `FUEL` against an oracle `TIMEOUT`."""
    return (lean == "RESOURCE" and (oracle.startswith("OK ") or oracle in ("EXC OutOfMemoryError", "TIMEOUT"))) \
        or (lean == "FUEL" and oracle == "TIMEOUT")


def smoke_case() -> tuple[str, list, str]:
    return ("fun f(a: Long): Long {\n    return a + 1L\n}\n",
            [("f", [9223372036854775807])], "OK -9223372036854775808")


# The gates (`lang_gates` in `ci/check.sh`, through `langdriver.py --shell`).
UNIT_TARGETS = ["KotlinTests", "Harness.Kotlin"]
GEN_DEV: list[tuple[int, int]] = []


def oracle_description() -> str:
    toolchain.check()
    return f"kotlinc {toolchain.PIN['version']} on Temurin {toolchain.PIN['jvm_version']}, java -ea"
