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

"""Java's plug-in for `tools/langdriver.py`, `tools/langmutate.py` and `lang_gates`
in `ci/check.sh` (interface: `tools/README.md`, "Language plug-ins").

The oracle is `Oracle.java` next to this file, under the pinned JDK
(`Languages/Java/oracle.toml`; `$LEANSEM_JDK`, default the JDK of `java` on PATH,
checked against the pin's `release` fields and sha256s), with exactly the
environment of `oracle.toml` (nothing inherited). Per program: the program is
copied into a fresh directory under its class's name and compiled with the pinned
javac flags into `prog/`; `Oracle.java` (package `lhl`) into `oracle/`; then each
case runs in its own JVM with the pinned runtime flags and a timeout of `TIMEOUT`
seconds (`TIMEOUT` on expiry). Case arguments are JSON values converted by the
called method's parameter types (`Oracle.arg`); integers outside the parameter's
range are refused on both sides. The Lean side runs `Java.run T.program FUEL func
[args]` and renders it with `tools/Harness/Java.lean`.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "..", "tools"))
import results  # noqa: E402

JAVA = os.path.dirname(os.path.dirname(HERE))
ORACLE = os.path.join(HERE, "Oracle.java")
PIN = tomllib.load(open(os.path.join(JAVA, "oracle.toml"), "rb"))


def jdk_home() -> str:
    # <home>/bin/java
    found = shutil.which("java")
    default = os.path.dirname(os.path.dirname(os.path.realpath(found))) if found else ""
    return os.environ.get("LEANSEM_JDK") or default


JDK = jdk_home()
FUEL = 10000000
TIMEOUT = 30

COMMENT = "//"
EXT = ".java"
ORACLE_NAME = "java"
FRONTEND = "Languages/Java/Frontend/java2lhl.py"   # relative to the repository

# Mutation testing (`tools/langmutate.py`).
BUILD_TARGETS = ["Java.Semantics.Interp", "Harness.Java"]
COPY = ["Core", "Proofs", "Languages", "tools", "lakefile.toml", "lake-manifest.json",
        "lean-toolchain", "Core.lean", "Proofs.lean"]
MUTANT_LEAN_TIMEOUT = 60


def oracle_env() -> dict[str, str]:
    """The oracle's whole environment: `oracle.toml`'s `env` and nothing inherited
    (in particular none of `env_unset`)."""
    env = dict(PIN.get("env", {}))
    assert not set(env) & set(PIN["env_unset"])
    return env


def check_jdk() -> None:
    """The JDK is the pinned one: its `release` fields and the binaries' sha256."""
    if not JDK:
        raise RuntimeError("no java on PATH: set LEANSEM_JDK to the JDK's home directory")
    rel = dict(re.findall(r'^(\w+)="(.*)"$', open(os.path.join(JDK, "release")).read(), re.M))
    for k, v in PIN["release"].items():
        if rel.get(k) != v:
            raise RuntimeError(f"JDK at {JDK} has {k}={rel.get(k)!r}, not the pinned {v!r}")
    for f, k in (("bin/java", "java_sha256"), ("lib/modules", "modules_sha256")):
        h = hashlib.sha256(open(os.path.join(JDK, f), "rb").read()).hexdigest()
        if h != PIN[k]:
            raise RuntimeError(f"{JDK}/{f} has sha256 {h}, not the pinned {PIN[k]}")


def oracle_identity() -> list[object]:
    """The JDK (checked against the pin), the pin, the oracle and its environment."""
    check_jdk()
    return [PIN["java_sha256"], PIN["modules_sha256"], results.file_hash(os.path.join(JAVA, "oracle.toml")),
            results.file_hash(ORACLE), sorted(oracle_env().items()), TIMEOUT]


def frontend_identity(frontend: str) -> list[object]:
    """The frontend's sources (the translator, the kind table, the javac dumper)
    and the pin (the JDK it runs)."""
    fdir = os.path.dirname(os.path.realpath(frontend))
    return [results.file_hash(os.path.realpath(frontend)),
            results.file_hash(os.path.join(fdir, "kinds.py")),
            results.file_hash(os.path.join(fdir, "JavaDump.java")),
            results.file_hash(os.path.join(fdir, "..", "oracle.toml"))]


def translate(path: str, frontend: str) -> dict:
    t = subprocess.run([sys.executable, frontend, "--src", path, "--module", "T"],
                       capture_output=True, text=True)
    return {"rc": t.returncode, "stdout": t.stdout, "stderr": t.stderr}


def check_arg(v: object) -> None:
    if isinstance(v, list):
        for x in v:
            if x is not None and (isinstance(x, bool) or not isinstance(x, int)):
                raise ValueError(f"list argument element outside Long: {x!r}")
            if isinstance(x, int) and not -2 ** 63 <= x < 2 ** 63:
                raise ValueError(f"list argument element outside long: {x}")
    elif isinstance(v, bool) or v is None:
        pass
    elif isinstance(v, int):
        if not -2 ** 63 <= v < 2 ** 63:
            raise ValueError(f"argument outside long: {v}")
    else:
        raise ValueError(f"case argument outside the slice: {v!r}")


def class_name(src: str) -> str:
    m = re.search(r"^\s*(?:public\s+|final\s+)*class\s+(\w+)", src, re.M)
    if not m:
        raise RuntimeError("no top-level class")
    return m.group(1)


def javac(out: str, srcs: list[str]) -> None:
    r = subprocess.run([os.path.join(JDK, "bin", "javac"), *PIN["compiler_flags"], "-d", out, *srcs],
                       capture_output=True, text=True, env=oracle_env())
    if r.returncode != 0:
        raise RuntimeError(f"javac failed: {r.stderr}")


def run_oracle(path: str, cases: list) -> list[str] | None:
    check_jdk()
    for _, args in cases:
        for a in args:
            check_arg(a)
    src = open(path).read()
    cls = class_name(src)
    out = []
    with tempfile.TemporaryDirectory(prefix="lhl-java-") as d:
        os.makedirs(os.path.join(d, "src"))
        prog = os.path.join(d, "src", cls + ".java")
        shutil.copyfile(path, prog)
        javac(os.path.join(d, "prog"), [prog])
        javac(os.path.join(d, "oracle"), [ORACLE])
        cp = os.path.join(d, "oracle") + os.pathsep + os.path.join(d, "prog")
        for f, args in cases:
            try:
                r = subprocess.run([os.path.join(JDK, "bin", "java"), *PIN["runtime_flags"], "-cp", cp,
                                    "lhl.Oracle", cls, f, json.dumps(args)],
                                   capture_output=True, text=True, timeout=TIMEOUT, env=oracle_env(), cwd=d)
            except subprocess.TimeoutExpired:
                out.append("TIMEOUT")
                continue
            lines = r.stdout.splitlines()
            if r.returncode != 0 or len(lines) != 1:
                raise RuntimeError(f"oracle failed on {f} {args}: rc={r.returncode} {r.stdout} {r.stderr}")
            out.append(lines[0])
    return out


def lean_tree(v: object) -> str:
    if v is None:
        return ".null"
    if isinstance(v, bool):
        return f"(.bool {'true' if v else 'false'})"
    if isinstance(v, int):
        return f"(.int ({v}))"
    if isinstance(v, list):
        return "(.list [" + ", ".join(lean_tree(x) for x in v) + "])"
    raise ValueError(f"case argument outside the slice: {v!r}")


def lean_prepare(translation: str) -> str:
    return translation.replace("import Java.Semantics.Interp",
                               "import Java.Semantics.Interp\nimport Harness.Java", 1) + \
        "\nset_option maxRecDepth 100000"


def lean_case(func: str, args: list) -> str:
    for a in args:
        check_arg(a)
    a = ", ".join(lean_tree(x) for x in args)
    return f"#eval IO.println (Harness.Java.outcome (Java.run T.program {FUEL} {json.dumps(func)} [{a}]))"


def undecided(oracle: str, lean: str) -> bool:
    """`RESOURCE` (a list beyond `maxListLen`) against a value, an
    `OutOfMemoryError` or a timeout; `FUEL` against an oracle `TIMEOUT`."""
    return (lean == "RESOURCE" and (oracle.startswith("OK ") or oracle in ("EXC OutOfMemoryError", "TIMEOUT"))) \
        or (lean == "FUEL" and oracle == "TIMEOUT")


def smoke_case() -> tuple[str, list, str]:
    return ("class Smoke {\n  static long f(long a) {\n    return a + 1L;\n  }\n}\n",
            [("f", [9223372036854775807])], "OK -9223372036854775808")


# The gates (`lang_gates` in `ci/check.sh`, through `langdriver.py --shell`).
UNIT_TARGETS = ["JavaTests", "Harness.Java"]
GEN_DEV: list[tuple[int, int]] = []


def oracle_description() -> str:
    check_jdk()
    r = subprocess.run([os.path.join(JDK, "bin", "java"), "-version"], capture_output=True, text=True,
                       env=oracle_env())
    return " ".join(r.stderr.splitlines()[1:2]).strip()
