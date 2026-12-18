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

"""The C# oracle: compile a program with the pinned csc (`Languages/CSharp/oracle.toml`,
`Frontend/cstool.py`) into a library, and run each case in its own process under
the harness `Harness/Harness.cs`.

    oracle.py PROGRAM.cs CASES.json      (CASES.json: [[method, [args...]], ...])

Prints one outcome line per case: the harness's `OK <value>` or `EXC <class>`,
`TIMEOUT` after CASE_SECONDS, or `FATAL <first line of stderr>` when the process
dies without an outcome (a stack overflow, which .NET does not let a program
catch). A failed compile, or a case the harness cannot run (exit 2: arguments
outside the parameter types), ends the oracle with exit 1 (an `error` in the
drivers).
"""

from __future__ import annotations

import glob
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "Frontend"))
import cstool  # noqa: E402

CASE_SECONDS = 10


def harness() -> str:
    return cstool.build_tool("Harness", sorted(glob.glob(os.path.join(HERE, "Harness", "*.cs"))), [])


def build(path: str, d: str) -> str:
    dll = os.path.join(d, "prog.dll")
    r = cstool.csc([path], dll)
    if r.returncode != 0:
        sys.exit(f"oracle.py: compile failed:\n{r.stdout}\n{r.stderr}")
    return dll


def run_case(h: str, dll: str, func: str, args: list) -> str:
    try:
        r = cstool.run_tool(h, [dll, func, json.dumps(args)], timeout=CASE_SECONDS)
    except subprocess.TimeoutExpired:
        return "TIMEOUT"
    lines = r.stdout.splitlines()
    if r.returncode == 0 and len(lines) == 1:
        return lines[0]
    if r.returncode == 2:
        sys.exit(f"oracle.py: harness cannot run {func} {json.dumps(args)}: {r.stderr.strip()}")
    err = [ln for ln in r.stderr.strip().splitlines() if ln.strip()]
    first = err[0] if err else f"exit {r.returncode}"
    return "FATAL " + " ".join(first.split())


def main() -> None:
    cstool.version()
    path, cases = sys.argv[1], json.load(open(sys.argv[2]))
    h = harness()
    with tempfile.TemporaryDirectory() as d:
        dll = build(path, d)
        for func, args in cases:
            print(run_case(h, dll, func, args), flush=True)


if __name__ == "__main__":
    main()
