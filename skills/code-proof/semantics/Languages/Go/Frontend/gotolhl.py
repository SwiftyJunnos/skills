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

"""Translate a Go program's functions into the Lean Go slice
(`Languages/Go/Semantics/Syntax.lean`).

    gotolhl.py --src FILE.go --module NS > out.lean

Compile first: the program must pass `go vet` and build with gc under the
pinned toolchain (`Frontend/gotool.py`), in a module of language version 1.27,
with a stub `func main() {}` in a second file (the program itself may not
define `main`). Then the analyser `gotolhl/` (go/parser + go/types) classifies
every node, operator and predeclared identifier (`gotolhl/table.go`,
`FEATURES.md`), rejects what is outside the slice or beyond the size bounds
(README, "Limits"), and prints each function's Lean literal; this script renders the module with the shared emitter
(`Core/Frontend/lean_module.py`).

Exit 0 a translation; 3 a rejection, one stderr line `REJECT <reason>`; anything
else is an internal error (never mapped to 3).
"""

from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gotool  # noqa: E402
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "Core", "Frontend"))
import lean_module  # noqa: E402

ANALYSER = os.path.join(HERE, "gotolhl")


def analyser_sources() -> list[str]:
    return sorted(glob.glob(os.path.join(ANALYSER, "*.go"))) + [os.path.join(ANALYSER, "go.mod")]


def analyser() -> str:
    """The analyser binary, built once per source hash into the Go cache."""
    h = hashlib.sha256()
    for p in analyser_sources():
        h.update(os.path.basename(p).encode() + b"\0" + open(p, "rb").read() + b"\0")
    h.update(gotool.version().encode())
    exe = os.path.join(gotool.CACHE, "bin", "gotolhl-" + h.hexdigest()[:16])
    if not os.path.exists(exe):
        os.makedirs(os.path.dirname(exe), exist_ok=True)
        tmp = f"{exe}.{os.getpid()}.tmp"
        r = gotool.go(["build", "-o", tmp, "."], cwd=ANALYSER)
        if r.returncode != 0:
            raise RuntimeError(f"building the analyser failed:\n{r.stderr}")
        os.replace(tmp, exe)
    return exe


def reject(msg: str) -> None:
    print("REJECT " + " ".join(msg.split()), file=sys.stderr)
    sys.exit(3)


def compile_first(src: str) -> None:
    """`go vet` and a gc build of the program, as the oracle compiles it."""
    with tempfile.TemporaryDirectory() as d:
        open(os.path.join(d, "go.mod"), "w").write(gotool.GO_MOD)
        open(os.path.join(d, "prog.go"), "w").write(src)
        for args in (["vet", "./prog.go"], None):
            if args is None:
                open(os.path.join(d, "lhlmain.go"), "w").write("package main\n\nfunc main() {}\n")
                args = ["build", "-o", os.devnull, "."]
            r = gotool.go(args, cwd=d)
            if r.returncode != 0:
                lines = [ln for ln in r.stderr.splitlines() if ln.strip() and not ln.startswith("#")]
                reject(f"go {args[0]}: " + "; ".join(lines[:3]))


def translate(path: str, module: str) -> str:
    src = open(path).read()
    compile_first(src)
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "prog.go")
        shutil.copy(path, p)
        r = subprocess.run([analyser(), p], capture_output=True, text=True, env=gotool.env())
    if r.returncode == 3:
        sys.stderr.write(r.stderr)
        sys.exit(3)
    if r.returncode != 0:
        raise RuntimeError(f"analyser failed (exit {r.returncode}):\n{r.stderr}")
    funcs = json.loads(r.stdout)
    out = lean_module.render(module, os.path.basename(path), "gotolhl.py", funcs,
                             imports="Go.Semantics.Interp", opens="Go")
    # Terms as deep as the analyser's maxDepth elaborate only above Lean's
    # default maxRecDepth (512): raise it before the definitions.
    return out.replace("open Go\n", "open Go\nset_option maxRecDepth 100000\n", 1)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src")
    ap.add_argument("--module")
    ap.add_argument("--kinds", action="store_true", help="the analyser's --kinds listing")
    a = ap.parse_args()
    # The toolchain first: an unpinned go is an error (exit 1), never a rejection.
    gotool.version()
    if a.kinds:
        sys.stdout.write(subprocess.run([analyser(), "--kinds"], capture_output=True, text=True,
                                        check=True, env=gotool.env()).stdout)
        return
    if not a.src or not a.module:
        ap.error("--src and --module are required")
    print(translate(a.src, a.module))


if __name__ == "__main__":
    main()
