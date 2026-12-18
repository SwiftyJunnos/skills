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

"""<Lang>'s plug-in for `tools/langdriver.py` and `tools/langmutate.py`
(interface: `tools/README.md`, "Adding a language"; reference:
`Languages/C/Conformance/oracle/hooks.py`). A change to this directory needs
maintainer review: it defines what "agreeing with the oracle" means.

Every function here runs the real tool; the driver caches the results
(`tools/results.py`) keyed by the program and the identities below, and this
file's own hash.
"""

from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "..", "tools"))
import results  # noqa: E402,F401

COMMENT = "//"          # case lines: `// lhl-case: FUNC ARGS_JSON`, `// expect-reject: REASON`
EXT = ".TODO"           # program file extension
ORACLE_NAME = "oracle"  # the key of the oracle's outcome in a `diverge` line
FRONTEND = "Languages/TODO/Frontend/TODO2lhl.py"   # relative to the repository

# Mutation testing (`tools/langmutate.py`).
BUILD_TARGETS = ["TODO.Semantics.Interp", "Harness.TODO"]
COPY = ["Core", "Proofs", "Languages", "tools", "lakefile.toml", "lake-manifest.json",
        "lean-toolchain", "Core.lean", "Proofs.lean"]
MUTANT_LEAN_TIMEOUT = 60

# The gates (`lang_gates` in `ci/check.sh`).
UNIT_TARGETS = ["TODOTests", "Harness.TODO"]
GEN_DEV = [(1, 200), (2, 200), (3, 200)]   # (seed, count) of generators/gen.py; dev seeds only


def oracle_identity() -> list[object]:
    """Everything an oracle result depends on besides the program and its cases:
    the compiler's own version report, `oracle.toml`, every wrapper script, and the
    oracle's environment. The oracle runs with a FIXED environment declared in
    `oracle.toml` (`env`; plus whatever the toolchain needs, also declared), never
    inherited from the caller (`subprocess.run(..., env=<that dict>)`, not
    `{**os.environ, ...}`), and that environment is part of this identity."""
    raise NotImplementedError


def frontend_identity(frontend: str) -> list[object]:
    """Every file the frontend imports or reads (its own modules, its language
    definition, tables) and the parser it uses (its version). The driver adds the
    shared emitter `Core/Frontend/lean_module.py` and this file's hash itself; a
    file missing here is a stale cache hit after it changes."""
    raise NotImplementedError


def translate(path: str, frontend: str) -> dict:
    """Run `<frontend> --src path --module T`: {rc, stdout, stderr}; rc 0 = a
    translation (stdout: the Lean module), 3 = a deliberate rejection (stderr: one
    line `REJECT <reason>`; an `expect-reject:` reason must appear in it,
    word-bounded), anything else = a crash (an `error` verdict, not cached). The
    frontend must never map its own internal errors to exit 3."""
    raise NotImplementedError


def run_oracle(path: str, cases: list) -> list[str] | None:
    """One outcome line per case (`tools/README.md`, outcome format), or None if
    the whole program timed out (the driver then calls it once per case, and a
    case that still returns None is `TIMEOUT`). Exactly one line per case: string
    values escaped as `tools/README.md` says. A compiled oracle compiles once per program, runs
    each case in its own process with a per-case timeout (`TIMEOUT`); an uncaught
    throw or panic is that case's `EXC` line; a failed compile raises (an `error`
    verdict)."""
    raise NotImplementedError


def lean_prepare(translation: str) -> str:
    """The run file's header and module: the translation plus the harness import."""
    raise NotImplementedError


def lean_case(func: str, args: list) -> str:
    """The `#eval` line for one case, fuel included, printing one outcome line.
    String arguments go through the same Lean string-literal encoder as the
    frontend's constants (`Core/Frontend/lean_module.lean_str`: Lean escapes only;
    never `json.dumps`, whose `\b`/`\f` Lean rejects)."""
    raise NotImplementedError


def undecided(oracle: str, lean: str) -> bool:
    """True only where neither side decides the case alike (Lean `FUEL` against
    `TIMEOUT`, Lean `RESOURCE` against an out-of-memory outcome); never for a
    `STUCK` or `ABRUPT` Lean line."""
    return lean == "FUEL" and oracle == "TIMEOUT"


def smoke_case() -> tuple[str, list, str]:
    """(program text, cases, the one expected outcome line) for the oracle smoke test."""
    raise NotImplementedError


def oracle_description() -> str:
    """One line naming the oracle as it reports itself (shown by the gate)."""
    raise NotImplementedError
