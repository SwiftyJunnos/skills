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

"""The Go oracle: compile a program with the pinned gc (`Languages/Go/oracle.toml`,
`Frontend/gotool.py`) together with the harness `lhlmain.go`, and run each case
in its own process.

    oracle.py PROGRAM.go CASES.json      (CASES.json: [[func, [args...]], ...])

Prints one outcome line per case (`lhlmain.go`): `OK <value>`, `EXC panic:<kind>`,
`TIMEOUT` after CASE_SECONDS, or `FATAL <first line of stderr>` when the process
dies without an outcome (a fatal runtime error, such as running out of memory).
The program's functions are reached through a generated `lhlfuncs.go` mapping
each top-level function name to the function; the names come from the helper
`lhlfuncs/` (go/parser of the pinned toolchain), never from the text, so every
layout gc accepts is found and nothing in a comment is. A failed compile ends
the oracle with exit 1 (an `error` in the drivers).
"""

from __future__ import annotations

import glob
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "Frontend"))
import gotool  # noqa: E402

CASE_SECONDS = 10
# Address-space cap of a case's process: a program that allocates without
# bound fails fast (FATAL) instead of exhausting the machine.
MEMORY_CAP = 4 << 30


HELPER = os.path.join(HERE, "lhlfuncs")


def helper_sources() -> list[str]:
    return sorted(glob.glob(os.path.join(HELPER, "*.go"))) + [os.path.join(HELPER, "go.mod")]


def helper() -> str:
    """The `lhlfuncs` binary, built once per source hash into the Go cache."""
    h = hashlib.sha256()
    for p in helper_sources():
        h.update(os.path.basename(p).encode() + b"\0" + open(p, "rb").read() + b"\0")
    h.update(gotool.version().encode())
    exe = os.path.join(gotool.CACHE, "bin", "lhlfuncs-" + h.hexdigest()[:16])
    if not os.path.exists(exe):
        os.makedirs(os.path.dirname(exe), exist_ok=True)
        tmp = f"{exe}.{os.getpid()}.tmp"
        r = gotool.go(["build", "-o", tmp, "."], cwd=HELPER)
        if r.returncode != 0:
            sys.exit(f"oracle.py: building lhlfuncs failed:\n{r.stderr}")
        os.replace(tmp, exe)
    return exe


def funcs_of(path: str) -> list[str]:
    """The program's top-level functions, as go/parser reads the file."""
    r = subprocess.run([helper(), path], capture_output=True, text=True, env=gotool.env())
    if r.returncode != 0:
        sys.exit(f"oracle.py: lhlfuncs failed:\n{r.stderr}")
    return r.stdout.split()


def build(path: str, d: str) -> str:
    open(os.path.join(d, "go.mod"), "w").write(gotool.GO_MOD)
    shutil.copy(path, os.path.join(d, "prog.go"))
    shutil.copy(os.path.join(HERE, "lhlmain.go"), os.path.join(d, "lhlmain.go"))
    names = funcs_of(path)
    with open(os.path.join(d, "lhlfuncs.go"), "w") as w:
        w.write("package main\n\nvar lhlFuncs = map[string]any{\n")
        for n in names:
            w.write(f"\t{json.dumps(n)}: {n},\n")
        w.write("}\n")
    exe = os.path.join(d, "prog")
    r = gotool.go(["build", "-o", exe, "."], cwd=d)
    if r.returncode != 0:
        sys.exit(f"oracle.py: build failed:\n{r.stderr}")
    return exe


def limit() -> None:
    import resource
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_CAP, MEMORY_CAP))


def run_case(exe: str, func: str, args: list) -> str:
    try:
        r = subprocess.run([exe, func, json.dumps(args)], capture_output=True, text=True,
                           timeout=CASE_SECONDS, env=gotool.run_env(), preexec_fn=limit)
    except subprocess.TimeoutExpired:
        return "TIMEOUT"
    lines = r.stdout.splitlines()
    if r.returncode == 0 and len(lines) == 1:
        return lines[0]
    err = r.stderr.strip().splitlines()
    first = err[0] if err else f"exit {r.returncode}"
    # Every panic of the call is recovered by the harness: a `panic:` here is
    # the harness's own (an argument it cannot build, a value it cannot print).
    if not first.startswith("fatal error:") and not first.startswith("runtime:"):
        sys.exit(f"oracle.py: harness failure on {func}: {r.stderr[-2000:]}")
    return "FATAL " + " ".join(first.split())


def main() -> None:
    gotool.version()
    path, cases = sys.argv[1], json.load(open(sys.argv[2]))
    with tempfile.TemporaryDirectory() as d:
        exe = build(path, d)
        for func, args in cases:
            print(run_case(exe, func, args), flush=True)


if __name__ == "__main__":
    main()
