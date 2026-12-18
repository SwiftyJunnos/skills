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

"""Python's plug-in for `tools/langdriver.py`, `tools/langmutate.py` and
`lang_gates` in `ci/check.sh`
(interface: `tools/README.md`, "Language plug-ins").

The oracle is `oracle.py` next to this file, under the pinned CPython
(`Languages/Python/oracle.toml`; `$LEANSEM_PYTHON`, default `python3`), with
exactly the environment of `oracle.toml` (nothing inherited) and a timeout of 20 s
plus 12 s per case. Case arguments are
JSON values: arrays are lists, `{"tuple": [...]}` is a tuple. The Lean side runs
`Py.run T.program FUEL func [args]` and renders it with `tools/Harness/Python.lean`.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "..", "tools"))
import results  # noqa: E402
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "..", "Core", "Frontend"))
import lean_module  # noqa: E402

PY = os.path.dirname(os.path.dirname(HERE))
ORACLE = os.path.join(HERE, "oracle.py")
# Resolved on the caller's PATH once: the oracle itself runs with no PATH.
PIN_PY = shutil.which(os.environ.get("LEANSEM_PYTHON", "python3")) or os.environ.get("LEANSEM_PYTHON", "python3")
FUEL = 100000

COMMENT = "#"
EXT = ".py"
ORACLE_NAME = "cpython"
FRONTEND = "Languages/Python/Frontend/py2lhl.py"   # relative to the repository

# Mutation testing (`tools/langmutate.py`).
BUILD_TARGETS = ["Python.Semantics.Interp", "Harness.Python"]
COPY = ["Core", "Proofs", "Languages", "tools", "lakefile.toml", "lake-manifest.json",
        "lean-toolchain", "Core.lean", "Proofs.lean"]
MUTANT_LEAN_TIMEOUT = 60


def oracle_env() -> dict[str, str]:
    """The oracle's whole environment: `oracle.toml`'s `env` and nothing inherited
    (an ambient PYTHONINTMAXSTRDIGITS, PYTHONPATH, ... would change outcomes)."""
    return dict(tomllib.load(open(os.path.join(PY, "oracle.toml"), "rb")).get("env", {}))


def oracle_identity() -> list[object]:
    """What an oracle result depends on besides the program and its cases: the
    interpreter as it reports itself (version and build commit, under the
    oracle's environment), its pin, the oracle script and that environment."""
    who = subprocess.run(
        [PIN_PY, "-c", "import sys; print(sys.version); print(sys._git)"],
        capture_output=True, text=True, check=True, env=oracle_env()).stdout
    return [who, results.file_hash(os.path.join(PY, "oracle.toml")), results.file_hash(ORACLE),
            sorted(oracle_env().items())]


def frontend_identity(frontend: str) -> list[object]:
    """The frontend's source and the interpreter whose `ast` it parses with."""
    who = subprocess.run([PIN_PY, "-c", "import sys; print(sys.version)"],
                         capture_output=True, text=True, check=True).stdout
    return [results.file_hash(os.path.realpath(frontend)),
            results.file_hash(os.path.join(os.path.dirname(os.path.realpath(frontend)), "..", "oracle.toml")),
            who]


def translate(path: str, frontend: str) -> dict:
    t = subprocess.run([PIN_PY, frontend, "--src", path, "--module", "T"],
                       capture_output=True, text=True)
    return {"rc": t.returncode, "stdout": t.stdout, "stderr": t.stderr}


def py_obj(v: object) -> object:
    if isinstance(v, list):
        return [py_obj(x) for x in v]
    if isinstance(v, dict):
        return tuple(py_obj(x) for x in v["tuple"])
    return v


def run_oracle(path: str, cases: list) -> list[str] | None:
    with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False) as w:
        # The oracle sees the cases as Python values (tuples restored).
        w.write(repr([(f, [py_obj(a) for a in args]) for f, args in cases]))
        drv = w.name
    try:
        r = subprocess.run([PIN_PY, ORACLE, path, drv], capture_output=True, text=True,
                           timeout=20 + 12 * len(cases), env=oracle_env())
    except subprocess.TimeoutExpired:
        return None
    finally:
        os.unlink(drv)
    if r.returncode != 0:
        raise RuntimeError(f"oracle failed: {r.stderr}")
    return r.stdout.splitlines()


def lean_obj(v: object) -> str:
    if v is None:
        return ".none"
    if isinstance(v, bool):
        return f"(.bool {'true' if v else 'false'})"
    if isinstance(v, int):
        return f"(.int ({v}))"
    if isinstance(v, str):
        return f"(.str {lean_module.lean_str(v)})"
    if isinstance(v, list):
        return "(.list [" + ", ".join(lean_obj(x) for x in v) + "])"
    if isinstance(v, dict) and set(v) == {"tuple"}:
        return "(.tuple [" + ", ".join(lean_obj(x) for x in v["tuple"]) + "])"
    raise ValueError(f"case argument outside the slice: {v!r}")


def lean_prepare(translation: str) -> str:
    # One `#eval` per case (`lean_case`): large argument literals stay within maxRecDepth.
    return translation.replace("import Python.Semantics.Interp",
                               "import Python.Semantics.Interp\nimport Harness.Python", 1) + \
        "\nset_option maxRecDepth 100000"


def lean_case(func: str, args: list) -> str:
    a = ", ".join(lean_obj(x) for x in args)
    return f"#eval IO.println (Harness.Python.outcome (Py.run T.program {FUEL} {lean_module.lean_str(func)} [{a}]))"


def undecided(oracle: str, lean: str) -> bool:
    """`RESOURCE` (a repetition beyond `seqLimit`) against a CPython MemoryError or
    a value (the machine's memory decides between them), `FUEL` against an oracle
    `TIMEOUT` (the oracle did not finish the case)."""
    return (lean == "RESOURCE" and (oracle.startswith("OK ") or oracle == "EXC MemoryError")) or \
        (lean == "FUEL" and oracle == "TIMEOUT")


def smoke_case() -> tuple[str, list, str]:
    return "def f():\n    return [1]\n", [("f", [])], "OK [1]"


# The gates (`lang_gates` in `ci/check.sh`, through `langdriver.py --shell`).
UNIT_TARGETS = ["PythonTests", "Harness.Python"]
# (seed, count) of `generators/gen.py`: the generated dev corpus; held-out fifths not run.
GEN_DEV = [(1, 200), (2, 200), (3, 200)]


def oracle_description() -> str:
    return subprocess.run([PIN_PY, "-c", "import sys; print(sys.version.split()[0], sys._git[2])"],
                          capture_output=True, text=True, check=True).stdout.strip()
