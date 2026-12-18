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

"""TypeScript's plug-in for `tools/langdriver.py`, `tools/langmutate.py` and
`lang_gates` in `ci/check.sh` (interface: `tools/README.md`, "Language plug-ins").

The oracle is the pinned tsc 7.0.2 followed by the pinned Node 24.21.0: the program
is compiled in the controlled project (`Frontend/tsproject.py`: a fresh directory,
`prog.ts` and the tsconfig of `oracle.toml`; the `tsc -p --noEmit` gate must pass,
then tsc emits `out/prog.js` with noEmitOnError), and the emitted JavaScript runs
exactly as a JavaScript program does under the JavaScript oracle
(`Languages/JavaScript/Conformance/oracle/hooks.py`: instrumented for `RANGE`,
strict CommonJS in a fresh directory, environment `{NODE_OPTIONS: ""}` and nothing
else; tsc runs with `oracle.toml`'s `tsc_env`, empty). Both binaries are checked by
sha256. A case may name only a function the program declares at top level
(found from the emitted program's syntax by `decls.cjs`; anything else is an
`error`, not a verdict). Case arguments, outcomes, the Lean side (`Js.run` on the translation,
rendered by `tools/Harness/TypeScript.lean`) and `undecided` are JavaScript's.
"""

from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TS = os.path.dirname(os.path.dirname(HERE))
LANGS = os.path.dirname(TS)
sys.path.insert(0, os.path.join(LANGS, "..", "tools"))
import results  # noqa: E402
sys.path.insert(0, os.path.join(TS, "Frontend"))
import tsproject  # noqa: E402


def _load(name: str, path: str):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


JSH = _load("lhl_hooks_JavaScript_for_TypeScript",
            os.path.join(LANGS, "JavaScript", "Conformance", "oracle", "hooks.py"))
FUEL = JSH.FUEL
DECLS = os.path.join(HERE, "decls.cjs")

COMMENT = "//"
EXT = ".ts"
ORACLE_NAME = "tsc+node"
FRONTEND = "Languages/TypeScript/Frontend/ts2lhl.py"   # relative to the repository

BUILD_TARGETS = ["JavaScript.Semantics.Interp", "TypeScript.Semantics.Interp", "Harness.TypeScript"]
COPY = JSH.COPY
MUTANT_LEAN_TIMEOUT = 60


def oracle_env() -> dict[str, str]:
    """Node's environment (the JavaScript pin's `env`); tsc's is `tsc_env`."""
    return JSH.oracle_env()


def oracle_identity() -> list[object]:
    """tsc (its hash, checked against the pin, and its platform package with the
    lib.*.d.ts files it checks against), the pin, the project writer and
    tsc's environment; then the JavaScript plug-in this one runs and everything
    the JavaScript oracle depends on."""
    tsproject.tsc_bin()
    return [tsproject.PIN["tsc_linux_x64_sha256"], tsproject.package_hash(tsproject.PLATFORM), results.file_hash(os.path.join(TS, "oracle.toml")),
            results.file_hash(tsproject.__file__), sorted(tsproject.tsc_env().items()),
            results.file_hash(DECLS), results.file_hash(JSH.__file__), JSH.oracle_identity()]


def frontend_identity(frontend: str) -> list[object]:
    """The frontend's sources (translator, typed-tree dump, project writer), the
    pin, the TypeScript package the dump loads, tsc's platform package, and the JavaScript frontend it
    hands the emitted program to (with its own identity)."""
    fdir = os.path.dirname(os.path.realpath(frontend))
    js_frontend = os.path.join(fdir, "..", "..", "JavaScript", "Frontend", "js2lhl.py")
    return [results.file_hash(os.path.realpath(frontend)),
            results.file_hash(os.path.join(fdir, "ts_dump.mjs")),
            results.file_hash(os.path.join(fdir, "tsproject.py")),
            results.file_hash(os.path.join(fdir, "..", "oracle.toml")),
            tsproject.package_hash(), tsproject.package_hash(tsproject.PLATFORM),
            results.file_hash(JSH.__file__), JSH.frontend_identity(js_frontend)]


def translate(path: str, frontend: str) -> dict:
    t = subprocess.run([sys.executable, frontend, "--src", path, "--module", "T"],
                       capture_output=True, text=True)
    return {"rc": t.returncode, "stdout": t.stdout, "stderr": t.stderr}


def run_oracle(path: str, cases: list) -> list[str] | None:
    with tempfile.TemporaryDirectory(prefix="lhl-ts-") as d:
        tsproject.project(d, path)
        err = tsproject.gate(d)
        if err is not None:
            raise RuntimeError(f"tsc rejects the program: {err}")
        js = tsproject.emit(d)
        declared = declarations(js)
        unknown = sorted({f for f, _ in cases} - set(declared))
        if unknown:
            raise ValueError(f"cases name functions the program does not declare: {unknown}")
        return JSH.run_oracle(js, cases)


def declarations(js: str) -> list[str]:
    """The top-level function declarations of the emitted program, from its syntax
    (`decls.cjs`, the pinned Acorn), never from its text."""
    JSH.check_node()
    r = subprocess.run([JSH.PIN_NODE, DECLS, JSH.node_deps(), js], capture_output=True, text=True,
                       env=oracle_env(), check=True)
    return json.loads(r.stdout)


def lean_prepare(translation: str) -> str:
    return translation.replace("import TypeScript.Semantics.Interp",
                               "import TypeScript.Semantics.Interp\nimport Harness.TypeScript", 1) + \
        "\nset_option maxRecDepth 100000"


def lean_case(func: str, args: list) -> str:
    JSH.check_arg(args)
    a = ", ".join(JSH.lean_obj(x) for x in args)
    return f"#eval IO.println (Harness.TypeScript.outcome (Js.run T.program {FUEL} {json.dumps(func)} [{a}]))"


def undecided(oracle: str, lean: str) -> bool:
    return JSH.undecided(oracle, lean)


def smoke_case() -> tuple[str, list, str]:
    return "function f(): [number, null] {\n  return [1, null];\n}\n", [("f", [])], "OK [1,null]"


UNIT_TARGETS = ["TypeScriptTests", "Harness.TypeScript"]
GEN_DEV: list[tuple[int, int]] = []


def oracle_description() -> str:
    tsproject.tsc_bin()
    v = subprocess.run([tsproject.TSC, "--version"], capture_output=True, text=True, check=True,
                       env=tsproject.tsc_env()).stdout.strip()
    return f"tsc {v} + node {JSH.oracle_description()}"
