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

"""Mutation testing of the PTX slice against its unit tests and conformance corpus.

    mutate.py [--only ID ...] [--jobs N]

Each mutant of `mutants.py` (`MUTANTS = [(id, file, old, new)]`) is applied to a copy of
the repository's Lean side (`lakefile.toml`, the manifest, the toolchain and
`Languages/Ptx`, with `.lake/packages` linked).

A mutant of the semantics (a `.lean` file): `lake build Ptx` must succeed (else
`does-not-compile`) and `lake build PtxTests` must fail; a failing `#guard` kills it.

A mutant of the frontend (`Frontend/ptx2lhl.py`): the copy's `features_test.py` failing (a
rejection program accepted, or rejected for another reason) kills it; otherwise the copy's
`difftest.py`, run without results on the repository's built interpreter, must print an
outcome for some handwritten program other than the unmutated frontend's. Until an oracle
run is recorded that is a change of outcome, not yet a divergence from the GPU: the
unmutated outcomes are the reference.

The unmutated copy must pass first; an infrastructure error is reported as such, never as
a kill. One JSON line per mutant and a summary; exit 1 unless every mutant applies,
compiles and is killed. Standard library only. Run from anywhere.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
COPY = ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "Languages/Ptx"]
TIMEOUT = 3600


def load_mutants() -> list[tuple[str, str, str, str]]:
    spec = importlib.util.spec_from_file_location("ptx_mutants", os.path.join(HERE, "mutants.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.MUTANTS


def build(d: str, target: str) -> subprocess.CompletedProcess:
    return subprocess.run(["lake", "build", target], cwd=d, capture_output=True, text=True,
                          timeout=TIMEOUT)


def difftest_lines(conf: str) -> list[str] | None:
    """The interpreter's outcome per handwritten program, with `conf`'s frontend."""
    try:
        r = subprocess.run([sys.executable, os.path.join(conf, "difftest.py")], cwd=REPO,
                           capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return None
    lines = r.stdout.strip().splitlines()
    return lines if lines and lines[-1].startswith("LEAN=") or r.returncode == 0 else lines


def run_frontend(m: tuple[str, str, str, str], reference: list[str]) -> dict:
    mid, path, old, new = m
    with tempfile.TemporaryDirectory(dir=REPO, prefix=".ptxmut-") as d:
        shutil.copytree(os.path.join(REPO, "Languages", "Ptx"), os.path.join(d, "Ptx"))
        p = os.path.join(d, "Ptx", os.path.relpath(path, os.path.join("Languages", "Ptx")))
        src = open(p).read()
        if src.count(old) != 1:
            return {"mutant": mid, "verdict": "does-not-apply", "count": src.count(old)}
        open(p, "w").write(src.replace(old, new))
        conf = os.path.join(d, "Ptx", "Conformance")
        try:
            r = subprocess.run([sys.executable, os.path.join(conf, "features_test.py")],
                               capture_output=True, text=True, timeout=TIMEOUT)
        except subprocess.TimeoutExpired:
            return {"mutant": mid, "verdict": "infra-error", "log": "timeout"}
        if r.returncode != 0:
            return {"mutant": mid, "verdict": "killed", "by": "reject-corpus"}
        lines = difftest_lines(conf)
        if lines is None:
            return {"mutant": mid, "verdict": "infra-error", "log": "difftest timeout"}
        changed = [a for a, b in zip(lines, reference) if a != b] or (
            [] if len(lines) == len(reference) else ["(different number of lines)"])
        if changed:
            return {"mutant": mid, "verdict": "killed", "by": "outcome-changed",
                    "first": changed[0][:200]}
        return {"mutant": mid, "verdict": "survived"}


def run(m: tuple[str, str, str, str] | None) -> dict:
    mid = m[0] if m else "(unmutated)"
    with tempfile.TemporaryDirectory(dir=REPO, prefix=".ptxmut-") as d:
        for x in COPY:
            s = os.path.join(REPO, x)
            os.makedirs(os.path.dirname(os.path.join(d, x)), exist_ok=True)
            (shutil.copytree if os.path.isdir(s) else shutil.copy)(s, os.path.join(d, x))
        os.makedirs(os.path.join(d, ".lake"))
        os.symlink(os.path.realpath(os.path.join(REPO, ".lake", "packages")),
                   os.path.join(d, ".lake", "packages"))
        if m:
            _, path, old, new = m
            p = os.path.join(d, path)
            src = open(p).read()
            if src.count(old) != 1:
                return {"mutant": mid, "verdict": "does-not-apply", "count": src.count(old)}
            open(p, "w").write(src.replace(old, new))
        try:
            r = build(d, "Ptx")
            if r.returncode != 0:
                return {"mutant": mid, "verdict": "does-not-compile" if m else "infra-error",
                        "log": (r.stdout + r.stderr)[-2000:]}
            r = build(d, "PtxTests")
        except subprocess.TimeoutExpired:
            return {"mutant": mid, "verdict": "infra-error", "log": "timeout"}
        if r.returncode == 0:
            return {"mutant": mid, "verdict": "survived" if m else "pass"}
        out = r.stdout + r.stderr
        guard = "#guard" in out or "Expression" in out
        if not m:
            return {"mutant": mid, "verdict": "infra-error", "log": out[-2000:]}
        return {"mutant": mid, "verdict": "killed" if guard else "infra-error",
                "log": "" if guard else out[-2000:]}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--only", nargs="*", default=None)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    mutants = load_mutants()
    if args.only:
        mutants = [m for m in mutants if m[0] in args.only]
    base = run(None)
    print(json.dumps(base), flush=True)
    if base["verdict"] != "pass":
        return 1
    reference: list[str] = []
    if any(m[1].endswith(".py") for m in mutants):
        reference = difftest_lines(HERE) or []
        if not reference or not reference[-1].startswith("LEAN="):
            print(json.dumps({"mutant": "(unmutated frontend)", "verdict": "infra-error",
                              "log": "\n".join(reference)[-2000:]}))
            return 1

    def one(m):
        return run_frontend(m, reference) if m[1].endswith(".py") else run(m)

    counts: dict[str, int] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        for res in ex.map(one, mutants):
            counts[res["verdict"]] = counts.get(res["verdict"], 0) + 1
            print(json.dumps(res), flush=True)
    print(json.dumps({"summary": counts, "total": len(mutants)}))
    return 0 if counts.get("killed", 0) == len(mutants) else 1


if __name__ == "__main__":
    sys.exit(main())
