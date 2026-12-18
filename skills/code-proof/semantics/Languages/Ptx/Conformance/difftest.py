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

"""Differential test of the PTX semantics against GPU results.

    difftest.py [--results RESULTS.json] [PROGRAM.ptx ...]   (default: handwritten/*.ptx)

For each program: translate it (`Frontend/ptx2lhl.py`), run the interpreter on the launch
its header declares (`oracle/spec.py`) with `ex2` from the GPU's measured table, and
compare the outcome with the one `oracle/oracle.py` recorded in RESULTS.json, NaN results
of the words the header declares floating-point up to NaN-ness (`spec.normalize`). Without
`--results`, print the interpreter's outcomes only. Run from the repository root (it calls
`lake env lean`). Standard library only.

A result file whose `pinned_oracle` is false is a pre-check: agreement there is not
agreement with the pin (`../oracle.toml`), and programs the device cannot load are
reported as `ASM-FAIL` (not run). A case recorded for a different version of the program
(its `sha256`) is `STALE` and fails, as does a case without a recorded `sha256`.
"""

from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "oracle"))
import spec as specmod  # noqa: E402

FRONTEND = os.path.join(HERE, "..", "Frontend", "ptx2lhl.py")


def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_param(p: specmod.Param) -> str:
    if p.kind == "buf":
        return f".buf {p.value}"
    if p.kind in ("b32", "u64"):
        return f".{p.kind} {p.value:#x}"
    fields = ", ".join(
        f"(.ptr {v}, {off})" if fk == "ptr" else f"(.{fk} {v:#x}, {off})" for fk, v, off in p.fields)
    return f".bytes {p.value} [{fields}]"


def lean_case(path: str, table: dict[int, int], expected: str) -> str:
    text = open(path).read()
    sp = specmod.parse(text)
    r = subprocess.run([sys.executable, FRONTEND, "--src", path, "--module", "T"],
                       capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"{os.path.basename(path)}: frontend: {r.stderr.strip()}")
    names = "[" + ", ".join(lean_str(b.name) for b in sp.bufs) + "]"
    fmts = "[" + ", ".join("[" + ", ".join(lean_str(f) for f in b.fmts) + "]" for b in sp.bufs) + "]"
    bufs = "[" + ", ".join("[" + ", ".join(f"{w:#x}" for w in b.words) + "]" for b in sp.bufs) + "]"
    params = "[" + ", ".join(lean_param(p) for p in sp.params) + "]"
    tab = "[" + ", ".join(f"({k:#x}, {v:#x})" for k, v in sorted(table.items())) + "]"
    name = text.split(".entry", 1)[1].split("(", 1)[0].strip()
    return ("import Harness.Ptx\n" + r.stdout +
            f"\n#eval Harness.Ptx.runSpec T.prog {lean_str(name)} {sp.grid} {sp.block} {names} {fmts}\n"
            f"  {bufs}\n  {params}\n  {tab}\n  {lean_str(expected)}\n")


def run_lean(source: str) -> str:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(source)
    try:
        r = subprocess.run(["lake", "env", "lean", f.name], capture_output=True, text=True)
    finally:
        os.unlink(f.name)
    if r.returncode != 0:
        return "LEAN-ERROR " + (r.stdout + r.stderr).strip().replace("\n", " | ")[:400]
    return r.stdout.strip().splitlines()[-1] if r.stdout.strip() else "LEAN-ERROR no output"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--results")
    ap.add_argument("programs", nargs="*")
    a = ap.parse_args()
    programs = a.programs or sorted(glob.glob(os.path.join(HERE, "handwritten", "*.ptx")))
    results = json.load(open(a.results)) if a.results else None
    if results:
        print(f"oracle: {results['device']} cc {results['compute_capability']} driver "
              f"{results['driver']} target {results['target']} "
              f"assembler {results.get('assembler', '?')} "
              f"{'(PINNED)' if results['pinned_oracle'] else '(pre-check, not the pin)'}")
    counts: dict[str, int] = {}
    for path in programs:
        base = os.path.basename(path)
        case = (results or {}).get("cases", {}).get(base) if results else None
        sha = hashlib.sha256(open(path).read().encode()).hexdigest()
        if results and case is None:
            verdict, detail = "NO-RESULT", ""
        elif case and case.get("sha256") != sha:
            verdict, detail = "STALE", f"recorded for sha256 {case.get('sha256')}, the program is {sha}"
        elif case and case["outcome"] == "ASM-FAIL":
            verdict, detail = "ASM-FAIL", case.get("log", "")[:200]
        else:
            table = {int(k, 16): int(v, 16) for k, v in (case or {}).get("ex2", {}).items()}
            sp = specmod.parse(open(path).read())
            expected = specmod.normalize(sp, case["outcome"]) if case else ""
            got = run_lean(lean_case(path, table, expected))
            if not results:
                verdict, detail = "LEAN", got
            elif got == expected:
                verdict, detail = "AGREE", ""
            else:
                verdict, detail = "DIVERGE", f"\n    gpu:  {expected}\n    lean: {got}"
        counts[verdict] = counts.get(verdict, 0) + 1
        print(f"{verdict:9} {base} {detail}")
    print(" ".join(f"{k}={v}" for k, v in sorted(counts.items())))
    sys.exit(1 if counts.get("DIVERGE") or counts.get("NO-RESULT") or counts.get("STALE") else 0)


if __name__ == "__main__":
    main()
