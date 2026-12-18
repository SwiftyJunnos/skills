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

"""Translate a C# program's methods into the Lean C# slice
(`Languages/CSharp/Semantics/Syntax.lean`).

    cs2lhl.py --src FILE.cs --module NS > out.lean
    cs2lhl.py --kinds        (every SyntaxKind and OperationKind of the pinned Roslyn, and the table)

The analyser `cs2lhl/` (C#, on the pinned SDK's own Roslyn: the compiler that
compiles the oracle's programs) compiles the program first with exactly the
oracle's settings (`oracle.toml`: C# 14, nullable enabled, Debug, unchecked,
the Microsoft.NETCore.App.Ref reference pack); a compile error is a rejection.
Then every syntax node, token and trivia and every IOperation is looked up in
its table (`cs2lhl/Table.cs`, `FEATURES.md`), and the methods are translated
from the semantic model's IOperation trees, where the compiler has resolved
overloads, implicit conversions, target types and constants. This script
renders the module with the shared emitter (`Core/Frontend/lean_module.py`).

Exit 0 a translation; 3 a rejection, one stderr line `REJECT <reason>`; anything
else is an internal error (never mapped to 3).
"""

from __future__ import annotations

import argparse
import glob
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cstool  # noqa: E402
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "Core", "Frontend"))
import lean_module  # noqa: E402

ANALYSER = os.path.join(HERE, "cs2lhl")
# Lean's default recursion depth is too small for the term of a method nested
# as deep as the analyser admits (`Analyser.MaxDepth`): raised before the
# translated definitions, so every accepted program elaborates.
MAX_REC_DEPTH = "set_option maxRecDepth 100000\n"


def analyser_sources() -> list[str]:
    return sorted(glob.glob(os.path.join(ANALYSER, "*.cs")))


def analyser() -> str:
    return cstool.build_tool("Analyser", analyser_sources(),
                             [os.path.join(cstool.ROSLYN, "Microsoft.CodeAnalysis.dll"),
                              os.path.join(cstool.ROSLYN, "Microsoft.CodeAnalysis.CSharp.dll")])


def translate(path: str, module: str) -> str:
    r = cstool.run_tool(analyser(), [cstool.REFPACK, path])
    if r.returncode == 3:
        sys.stderr.write(r.stderr)
        sys.exit(3)
    if r.returncode != 0:
        raise RuntimeError(f"analyser failed (exit {r.returncode}):\n{r.stdout[-2000:]}\n{r.stderr[-4000:]}")
    funcs = json.loads(r.stdout)
    out = lean_module.render(module, os.path.basename(path), "cs2lhl.py", funcs,
                             imports="CSharp.Semantics.Interp", opens="CSharp")
    head = f"namespace {module}\n"
    return out.replace(head, MAX_REC_DEPTH + head, 1)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src")
    ap.add_argument("--module")
    ap.add_argument("--kinds", action="store_true")
    a = ap.parse_args()
    # The toolchain first: an unpinned dotnet is an error (exit 1), never a rejection.
    cstool.version()
    if a.kinds:
        r = cstool.run_tool(analyser(), ["--kinds"])
        if r.returncode != 0:
            raise RuntimeError(r.stderr)
        sys.stdout.write(r.stdout)
        return
    if not a.src or not a.module:
        ap.error("--src and --module are required")
    print(translate(a.src, a.module))


if __name__ == "__main__":
    main()
