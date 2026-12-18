#!/usr/bin/env -S uv run --script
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

# /// script
# requires-python = "==3.13.*"
# dependencies = []
# ///

"""Check the breeze lane's worked examples: each compiles, and its
verdict rests on the standard axioms only.

Every `references/*.lean` (the translation idioms, run by
`decide`) must compile with no error and no `sorry`.

Every `examples/<name>/Verify.lean` and `Verify_<sem>.lean` (sc), and the
README's demo `demo/<name>/Verify.lean`, must pass
`bin/breeze_check.py`, the checker a run uses: one verdict theorem stated
verbatim, no error, no `sorry`, standard axioms only, and the frozen hash in
the ledger (`LEDGER.md`, `LEDGER_<sem>.md`) matching the encoding and spec. An
example with a `difftest/` must also pass its native-run check,
`difftest/run.sh`: the encoding and the source agree on every input.

Builds the package first (`lake build` in `lean/`), then compiles the examples one at a
time. Run:

    bin/check_examples.py [NAME ...]

Exit codes: 0 all pass, 1 some example fails, 2 usage error.
"""

import argparse
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
EXAMPLES = ROOT / "examples"
DEMO = ROOT / "demo"
REFERENCE = ROOT / "references"
TIMEOUT_S = 600

sys.path.insert(0, str(ROOT / "bin"))
import breeze_check  # noqa: E402  # ty: ignore[unresolved-import]  # sys.path import


def run_lean(
    argv: list[str], cwd: Path, timeout: float | None = None, merge_stderr: bool = False
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        argv,
        cwd=cwd,
        timeout=timeout,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT if merge_stderr else subprocess.PIPE,
    )


def compile_problems(path: Path) -> tuple[str, list[str]]:
    """Lean's output on `path`, and the errors and `sorry`s in it."""
    try:
        proc = run_lean(["lake", "env", "lean", str(path)], cwd=LEAN, timeout=TIMEOUT_S)
    except subprocess.TimeoutExpired:
        return "", [f"lean timed out after {TIMEOUT_S} s"]
    out = proc.stdout + proc.stderr
    problems = [line for line in out.splitlines() if ": error" in line]
    if "declaration uses `sorry`" in out:
        problems.append("a declaration uses `sorry`")
    if proc.returncode != 0 and not problems:
        problems.append(f"lean exited {proc.returncode}: {out.strip()[:500]}")
    return out, problems


def check(example: Path) -> list[str]:
    """Problems with one example; empty when it passes. An example has `Verify.lean`
    (sequential, key `wp`) or one `Verify_<sem>.lean` per semantics it checks."""
    files = sorted(p for p in example.glob("Verify*.lean") if breeze_check.semantics_of(p))
    if not files:
        return [f"{example} has no Verify.lean or Verify_<sem>.lean"]
    for src_path in files:
        r = breeze_check.check(src_path, LEAN)
        if not r.ok:
            return [f"{src_path.name}: {r.line}", *r.details.strip().splitlines()[:20]]
    return []


#: `difftest/run.sh` exit status for "not checkable on this host" (e.g. no ASan for a fault
#: only ASan observes): reported as a skip, not a failure.
NOT_CHECKABLE = 3


def difftest(example: Path) -> list[str] | None:
    """Problems with the example's native-run check (`difftest/run.sh`): empty
    when the encoding and the source agree on every input, or there is none;
    None when the check cannot run on this host."""
    script = example / "difftest" / "run.sh"
    if not script.is_file():
        return []
    try:
        proc = run_lean(["bash", str(script)], cwd=example, timeout=TIMEOUT_S, merge_stderr=True)
    except subprocess.TimeoutExpired:
        return [f"difftest timed out after {TIMEOUT_S} s"]
    out = proc.stdout.strip().splitlines()
    if proc.returncode == NOT_CHECKABLE:
        print(f"skip {example.name} difftest: {out[-1] if out else 'not checkable here'}")
        return None
    return [] if proc.returncode == 0 else out[-20:] or [f"exit {proc.returncode}"]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("names", nargs="*", help="example directories (default: all)")
    args = ap.parse_args()
    every = sorted(p for d in (EXAMPLES, DEMO) for p in d.iterdir() if p.is_dir())
    if args.names:
        unknown = set(args.names) - {p.name for p in every}
        if unknown:
            print(f"unknown examples: {sorted(unknown)}", file=sys.stderr)
            return 2
        every = [p for p in every if p.name in args.names]
    build = run_lean(["lake", "build"], cwd=LEAN, merge_stderr=True)
    if build.returncode != 0:
        print(build.stdout, "lake build failed", sep="\n", file=sys.stderr)
        return 1
    failed = 0
    if not args.names:
        for ref in sorted(REFERENCE.glob("*.lean")):
            _, problems = compile_problems(ref)
            print(f"{'ok  ' if not problems else 'FAIL'} references/{ref.name}")
            for p in problems:
                print(f"     {p}")
            failed += bool(problems)
    for example in every:
        problems = check(example) or difftest(example) or []
        print(f"{'ok  ' if not problems else 'FAIL'} {example.name}")
        for p in problems:
            print(f"     {p}")
        failed += bool(problems)
    print(f"{failed} failure(s)" if failed else "all pass")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
