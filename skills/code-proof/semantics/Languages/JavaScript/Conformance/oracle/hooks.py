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

"""JavaScript's plug-in for `tools/langdriver.py`, `tools/langmutate.py` and
`lang_gates` in `ci/check.sh` (interface: `tools/README.md`, "Language plug-ins").

The oracle is `oracle.cjs` next to this file, under the pinned Node
(`Languages/JavaScript/oracle.toml`; `$LEANSEM_NODE`, default `node`, checked by
its sha256), with exactly the environment of `oracle.toml` (nothing inherited) and
a timeout of 20 s plus 5 s per case (on a timeout the driver reruns each case
alone; a case that still times out is `TIMEOUT`). The program is copied into a
fresh directory as `prog.cjs` (strict CommonJS, no package.json around it),
instrumented by `instrument.cjs` (every `+`/`-` result checked: a Number beyond the
safe integers ends the case as `RANGE`, the interpreter's outcome there), with a
`module.exports` line naming the called functions. Case arguments are JSON values:
arrays, safe integers, booleans, `null`, and `{"undefined": true}` for `undefined`
(numbers never pass through a lossy parse: a non-safe-integer argument is refused
on both sides). The Lean side runs `Js.run T.program FUEL func [args]` and
renders it with `tools/Harness/JavaScript.lean`.
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "..", "tools"))
import results  # noqa: E402

JS = os.path.dirname(os.path.dirname(HERE))
ORACLE = os.path.join(HERE, "oracle.cjs")
INSTRUMENT = os.path.join(HERE, "instrument.cjs")
PIN = tomllib.load(open(os.path.join(JS, "oracle.toml"), "rb"))
# Resolved on the caller's PATH once: the oracle itself runs with no PATH.
PIN_NODE = shutil.which(os.environ.get("LEANSEM_NODE", "node")) or os.environ.get("LEANSEM_NODE", "node")
FUEL = 100000
MAX_SAFE = 2 ** 53 - 1

COMMENT = "//"
EXT = ".js"
ORACLE_NAME = "node"
FRONTEND = "Languages/JavaScript/Frontend/js2lhl.py"   # relative to the repository

# Mutation testing (`tools/langmutate.py`).
BUILD_TARGETS = ["JavaScript.Semantics.Interp", "Harness.JavaScript"]
COPY = ["Core", "Proofs", "Languages", "tools", "lakefile.toml", "lake-manifest.json",
        "lean-toolchain", "Core.lean", "Proofs.lean"]
MUTANT_LEAN_TIMEOUT = 60


def oracle_env() -> dict[str, str]:
    """The oracle's whole environment: `oracle.toml`'s `env` and nothing inherited."""
    return dict(PIN.get("env", {}))


def check_node() -> None:
    """The node binary is the pinned one, byte for byte."""
    have = hashlib.sha256(open(os.path.realpath(PIN_NODE), "rb").read()).hexdigest()
    if have != PIN["binary_sha256"]:
        raise RuntimeError(f"node at {PIN_NODE} has sha256 {have}, not the pinned {PIN['binary_sha256']}")


def oracle_identity() -> list[object]:
    """The node binary (its hash, checked against the pin), the pin, the oracle
    script and the oracle's environment."""
    check_node()
    return [PIN["binary_sha256"], results.file_hash(os.path.join(JS, "oracle.toml")),
            results.file_hash(ORACLE), results.file_hash(INSTRUMENT), acorn_hash(),
            sorted(oracle_env().items())]


def frontend_identity(frontend: str) -> list[object]:
    """The frontend's sources (the translator, its type checker, the Acorn dump script), the pin
    (node and acorn versions) and the Acorn package the frontend loads."""
    fdir = os.path.dirname(os.path.realpath(frontend))
    return [results.file_hash(os.path.realpath(frontend)),
            results.file_hash(os.path.join(fdir, "acorn_dump.cjs")),
            results.file_hash(os.path.join(fdir, "jstypes.py")),
            results.file_hash(os.path.join(fdir, "..", "oracle.toml")),
            acorn_hash()]


def node_deps() -> str:
    """`$LEANSEM_NODE_DEPS`: the directory holding the pinned `node_modules/acorn`."""
    d = os.environ.get("LEANSEM_NODE_DEPS", "")
    if not d:
        raise RuntimeError("set LEANSEM_NODE_DEPS to the directory holding node_modules/acorn")
    return d


def acorn_hash() -> str:
    return results.file_hash(os.path.join(node_deps(), "node_modules", "acorn", "dist", "acorn.js"))


def translate(path: str, frontend: str) -> dict:
    t = subprocess.run([sys.executable, frontend, "--src", path, "--module", "T"],
                       capture_output=True, text=True)
    return {"rc": t.returncode, "stdout": t.stdout, "stderr": t.stderr}


def check_arg(v: object) -> None:
    if isinstance(v, list):
        for x in v:
            check_arg(x)
    elif isinstance(v, dict):
        if v != {"undefined": True}:
            raise ValueError(f"case argument outside the slice: {v!r}")
    elif isinstance(v, bool) or v is None:
        pass
    elif isinstance(v, int):
        if abs(v) > MAX_SAFE:
            raise ValueError(f"case argument beyond the safe integers: {v}")
    else:
        raise ValueError(f"case argument outside the slice: {v!r}")


def run_oracle(path: str, cases: list) -> list[str] | None:
    check_node()
    for _, args in cases:
        check_arg(args)
    names = sorted({f for f, _ in cases})
    with tempfile.TemporaryDirectory(prefix="lhl-js-") as d:
        prog = os.path.join(d, "prog.cjs")
        inst = subprocess.run([PIN_NODE, INSTRUMENT, node_deps(), path], capture_output=True, text=True,
                              env=oracle_env(), check=True).stdout
        with open(prog, "w") as w:
            w.write(inst)
            w.write("\n;module.exports = { " + ", ".join(names) + " };\n")
        drv = os.path.join(d, "cases.json")
        with open(drv, "w") as w:
            json.dump(cases, w)
        try:
            r = subprocess.run([PIN_NODE, ORACLE, prog, drv], capture_output=True, text=True,
                               timeout=20 + 5 * len(cases), env=oracle_env(), cwd=d)
        except subprocess.TimeoutExpired:
            return None
    if r.returncode != 0:
        raise RuntimeError(f"oracle failed: {r.stderr}")
    return r.stdout.splitlines()


def lean_obj(v: object) -> str:
    if v is None:
        return ".null"
    if isinstance(v, bool):
        return f"(.bool {'true' if v else 'false'})"
    if isinstance(v, int):
        return f"(.num ({v}))"
    if isinstance(v, list):
        return "(.arr [" + ", ".join(lean_obj(x) for x in v) + "])"
    if v == {"undefined": True}:
        return ".undef"
    raise ValueError(f"case argument outside the slice: {v!r}")


def lean_prepare(translation: str) -> str:
    return translation.replace("import JavaScript.Semantics.Interp",
                               "import JavaScript.Semantics.Interp\nimport Harness.JavaScript", 1) + \
        "\nset_option maxRecDepth 100000"


def lean_case(func: str, args: list) -> str:
    check_arg(args)
    a = ", ".join(lean_obj(x) for x in args)
    return f"#eval IO.println (Harness.JavaScript.outcome (Js.run T.program {FUEL} {json.dumps(func)} [{a}]))"


def undecided(oracle: str, lean: str) -> bool:
    """`RESOURCE` (a spread beyond `spreadLimit`) against a value or V8's
    stack-overflow `RangeError`; `FUEL` against an oracle `TIMEOUT`. `RANGE` is
    never dropped: the instrumented oracle reports it too."""
    return (lean == "RESOURCE" and (oracle.startswith("OK ") or oracle == "EXC RangeError")) or \
        (lean == "FUEL" and oracle == "TIMEOUT")


def smoke_case() -> tuple[str, list, str]:
    return '"use strict";\nfunction f() {\n  return [1, null];\n}\n', [("f", [])], "OK [1,null]"


# The gates (`lang_gates` in `ci/check.sh`, through `langdriver.py --shell`).
UNIT_TARGETS = ["JavaScriptTests", "Harness.JavaScript"]
GEN_DEV: list[tuple[int, int]] = []


def oracle_description() -> str:
    return subprocess.run([PIN_NODE, "-p", "process.version + ' v8 ' + process.versions.v8"],
                          capture_output=True, text=True, check=True, env=oracle_env()).stdout.strip()
