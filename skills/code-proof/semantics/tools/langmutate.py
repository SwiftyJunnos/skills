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

"""Language-neutral mutation testing: each mutant of
`Languages/<L>/Conformance/mutants.py` (`MUTANTS = [(id, file, old, new)]`) is a
deliberate bug in the interpreter, the library models or the frontend; it is
killed when `tools/langdriver.py`, run against a copy of the repository with the
mutant applied, reports a divergence, an unexpected rejection or a Lean timeout
on some program, or when a rejection program (`expect-reject:`) is accepted or
rejected for another reason: a frontend bound or check only a rejection program
can exercise.

    langmutate.py --lang L [--only ID] [--jobs N] PROGRAM ...

Per mutant: copy the hooks' `COPY` entries into a temporary directory (not a git
worktree: untracked work is mutated as it is), link `.lake/packages`, apply the
mutant, `lake build` the hooks' `BUILD_TARGETS`, run the driver with
`LEANSEM_LEAN_DIR` at the copy, the copy's frontend (`--frontend`) and
`LEANSEM_LEAN_TIMEOUT` at the hooks' `MUTANT_LEAN_TIMEOUT`. The unmutated corpus
must pass first; an infrastructure error is reported as `infra-error`, never as a
kill. One JSON line per mutant and a summary; exit 1 if a mutant survives or does
not apply. Standard library only.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import langdriver  # noqa: E402


def load_mutants(lang: str) -> list[tuple[str, str, str, str]]:
    path = os.path.join(REPO, "Languages", lang, "Conformance", "mutants.py")
    return langdriver.load_source(f"lhl_mutants_{lang}", path).MUTANTS


def driver(lang: str, *args: str) -> list[str]:
    return [sys.executable, os.path.join(HERE, "langdriver.py"), "--lang", lang, *args]


def run_mutant(lang: str, h, m: tuple[str, str, str, str], programs: list[str]) -> dict:
    mid, path, old, new = m
    src = open(os.path.join(REPO, path)).read()
    if src.count(old) != 1:
        return {"mutant": mid, "verdict": "does-not-apply"}
    with tempfile.TemporaryDirectory(dir=REPO, prefix=".mut-") as d:
        for x in h.COPY:
            s = os.path.join(REPO, x)
            (shutil.copytree if os.path.isdir(s) else shutil.copy)(s, os.path.join(d, x))
        os.makedirs(os.path.join(d, ".lake"))
        os.symlink(os.path.realpath(os.path.join(REPO, ".lake", "packages")),
                   os.path.join(d, ".lake", "packages"))
        open(os.path.join(d, path), "w").write(src.replace(old, new))
        b = subprocess.run(["lake", "build", *h.BUILD_TARGETS],
                           cwd=d, capture_output=True, text=True, timeout=1800)
        if b.returncode != 0:
            return {"mutant": mid, "verdict": "does-not-build", "message": (b.stdout + b.stderr)[-600:]}
        # The results store is shared: the mutant's sources are in every key it reads
        # (frontend identity, `results.lean_inputs` of the mutated copy).
        # A mutant that makes a terminating program loop shows as a Lean timeout,
        # an `error` verdict: a kill. A short timeout keeps such mutants cheap.
        env = {**os.environ, "LEANSEM_LEAN_DIR": d, "LEANSEM_LEAN_TIMEOUT": str(h.MUTANT_LEAN_TIMEOUT)}
        r = subprocess.run(driver(lang, "--frontend", os.path.join(d, h.FRONTEND), *programs),
                           env=env, capture_output=True, text=True, timeout=7200)
        rows = [json.loads(line) for line in r.stdout.splitlines() if line.strip()]
        # A kill is a divergence, a rejection (frontend exit 3) of an accepted
        # program, a rejection program accepted or rejected for another reason,
        # or a Lean run that times out (a mutant that makes a terminating
        # program loop). Any other error, a frontend crash included, is the
        # infrastructure's, never a kill.
        killed = any(x["verdict"] in ("diverge", "unexpected-reject", "reject-missing", "reject-wrong") or
                     (x["verdict"] == "error" and x.get("message", "").startswith("lean-timeout:"))
                     for x in rows)
        infra = [x for x in rows if x["verdict"] == "error" and not x.get("message", "").startswith("lean-timeout:")]
        if not killed and (infra or len(rows) != len(programs)):
            msg = infra[0].get("message", "") if infra else f"driver exit {r.returncode}: {r.stderr[-400:]}"
            return {"mutant": mid, "verdict": "infra-error", "message": msg[:400]}
        return {"mutant": mid, "verdict": "killed" if killed else "SURVIVED"}


def main(argv: list[str] | None = None) -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lang", required=True)
    ap.add_argument("--only")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("programs", nargs="+")
    a = ap.parse_args(argv)
    h = langdriver.load_hooks(a.lang)
    ms = [m for m in load_mutants(a.lang) if not a.only or m[0] == a.only]
    # The unmutated corpus must pass first: otherwise every mutant would be
    # "killed" by the corpus's own failure.
    base = subprocess.run(driver(a.lang, "--jobs", str(a.jobs), *a.programs),
                          capture_output=True, text=True, timeout=7200)
    if base.returncode != 0:
        sys.exit(f"langmutate: the unmutated corpus does not pass langdriver --lang {a.lang}:\n"
                 + base.stdout[-2000:] + base.stderr[-2000:])
    survived = 0
    with concurrent.futures.ThreadPoolExecutor(max(1, a.jobs)) as ex:
        for r in ex.map(lambda m: run_mutant(a.lang, h, m, a.programs), ms):
            print(json.dumps(r), flush=True)
            survived += r["verdict"] != "killed"
    print(json.dumps({"mutants": len(ms), "not_killed": survived}))
    sys.exit(1 if survived else 0)


if __name__ == "__main__":
    main()
