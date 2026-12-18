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


"""Replay a breeze-lane counterexample natively and say whether it reproduced.

Runs every replay file in the run directory:

- `replay.py`: `PYTHONHASHSEED=0 python3 replay.py`, in the run directory.
- `replay.c`: `gcc -g -O0 -ftrapv` on every `.c` file of the directory (the
  source under test has no `main`; `replay.c` has one), then the binary under
  `valgrind --error-exitcode=42`. A signal counts as reproduced: `-ftrapv`
  turns signed overflow into an abort (no UBSan on this machine), valgrind
  catches out-of-bounds and uninitialised reads. No valgrind: the binary runs
  plainly, and exit 42 or a signal still reproduces, but exit 0 is not run
  rather than not reproduced, since a memory error would be silent.
- `replay_sc.c` (concurrent code): `cc -g -O0 -pthread` with
  ThreadSanitizer when the compiler has it, run with
  `TSAN_OPTIONS=halt_on_error=1 exitcode=42`, so a data race the replay drives is
  reproduced. No ThreadSanitizer: the binary runs plainly, and a clean exit is NOT RUN
  (a race would be silent). `replay_<sem>.py` and `replay_<sem>.rs` run as their
  plain forms do. Each C replay is linked with the directory's other `.c` files except
  the other replays.
- `replay.rs`: `rustc --edition 2021 --test replay.rs` (which `mod`s or
  `include!`s the source), then the test binary. A failing test (exit 101) is
  a reproduction, and so is a test that calls `std::process::exit(42)`, the
  convention below (the harness itself never exits 42). No `rustc` on the
  machine: not run.

The convention every replay follows: exit **42** when the bug manifests (the
fault, the exception, the wrong value), **0** when the run behaves as the
spec says. Any other status is an error in the replay itself (an import that
fails, a typo), never a reproduction. A failing Rust test (101) counts too.

    breeze_replay.py .code-proof/breeze/<name>

Prints one line per replay, then `breeze-replay: REPRODUCED`, `NOT REPRODUCED`,
`NOT RUN (<why>)` or `ERROR (<why>)`.
Exit codes: 0 reproduced, 1 not reproduced, 3 not run, 4 error, 2 usage.
"""

import argparse
import os
import resource
import shutil
import subprocess
import sys
import tempfile
from enum import Enum
from pathlib import Path

BUG = 42
TIMEOUT_S = 120


class Outcome(Enum):
    REPRODUCED = 0
    NOT_REPRODUCED = 1
    NOT_RUN = 3
    ERROR = 4


def no_core() -> None:
    """valgrind writes `vgcore.*` into the cwd on a trap unless this is 0."""
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def run(cmd: list[str], cwd: Path, env: dict[str, str] | None = None) -> tuple[int, str]:
    """Status and combined output; a timeout is status -1000."""
    try:
        p = subprocess.run(
            cmd,
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            timeout=TIMEOUT_S,
            check=False,
            preexec_fn=no_core,
        )
    except subprocess.TimeoutExpired:
        return -1000, f"timed out after {TIMEOUT_S} s"
    return p.returncode, p.stdout + p.stderr


def tail(out: str, n: int = 15) -> str:
    return "\n".join(out.strip().splitlines()[-n:])


def by_status(status: int, out: str, *bugs: int) -> tuple[Outcome, str]:
    if status in bugs:
        return Outcome.REPRODUCED, tail(out)
    if status == 0:
        return Outcome.NOT_REPRODUCED, tail(out)
    if status == -1000:
        return Outcome.ERROR, out
    expected = " or ".join(map(str, bugs))
    return (
        Outcome.ERROR,
        f"replay exited {status}, neither {expected} nor 0\n{tail(out)}",
    )


def replay_py(d: Path, name: str = "replay.py") -> tuple[Outcome, str]:
    env = {**os.environ, "PYTHONHASHSEED": "0"}
    status, out = run([sys.executable, name], d, env)
    return by_status(status, out, BUG)


def sources_for(d: Path, name: str) -> list[str]:
    """`name` and the directory's other `.c` files, except the other replays (each
    has its own `main`)."""
    return sorted(
        p.name for p in d.glob("*.c") if p.name == name or not p.name.startswith("replay")
    )


def has_tsan(tmp: Path) -> bool:
    """Whether `cc` can build and run a ThreadSanitizer binary here."""
    src, exe = tmp / "t.c", tmp / "t"
    src.write_text("int main(void) { return 0; }\n")
    status, _ = run(["cc", "-fsanitize=thread", "-o", str(exe), str(src)], tmp)
    return status == 0 and run([str(exe)], tmp)[0] == 0


def replay_c_concurrent(d: Path, name: str) -> tuple[Outcome, str]:
    if shutil.which("cc") is None:
        return Outcome.NOT_RUN, "no cc"
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "replay")
        tsan = has_tsan(Path(tmp))
        flags = ["-g", "-O0", "-pthread", *(["-fsanitize=thread"] if tsan else [])]
        status, out = run(["cc", *flags, "-o", exe, *sources_for(d, name), "-lm"], d)
        if status != 0:
            return Outcome.ERROR, f"cc failed\n{tail(out)}"
        env = {**os.environ, "TSAN_OPTIONS": f"halt_on_error=1 exitcode={BUG}"}
        status, out = run([exe], d, env)
    note = "" if tsan else "no ThreadSanitizer: ran plainly\n"
    if status < 0 and status != -1000:
        return Outcome.REPRODUCED, f"{note}killed by signal {-status}\n{tail(out)}"
    if not tsan and status == 0:
        return Outcome.NOT_RUN, f"no ThreadSanitizer: a data race would be silent\n{tail(out)}"
    outcome, detail = by_status(status, out, BUG)
    return outcome, note + detail


def replay_c(d: Path, name: str = "replay.c") -> tuple[Outcome, str]:
    if name == "replay_sc.c":
        return replay_c_concurrent(d, name)
    if shutil.which("gcc") is None:
        return Outcome.NOT_RUN, "no gcc"
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "replay")
        sources = sources_for(d, name)
        status, out = run(["gcc", "-g", "-O0", "-ftrapv", "-o", exe, *sources, "-lm"], d)
        if status != 0:
            return Outcome.ERROR, f"gcc failed\n{tail(out)}"
        plain = shutil.which("valgrind") is None
        if plain:
            cmd, note = [exe], "no valgrind: ran plainly\n"
        else:
            cmd, note = ["valgrind", "-q", f"--error-exitcode={BUG}", exe], ""
        status, out = run(cmd, d)
    if status < 0 and status != -1000:
        return Outcome.REPRODUCED, f"{note}killed by signal {-status}\n{tail(out)}"
    if plain and status == 0:
        return (
            Outcome.NOT_RUN,
            f"no valgrind: a memory error would be silent\n{tail(out)}",
        )
    outcome, detail = by_status(status, out, BUG)
    return outcome, note + detail


def replay_rs(d: Path, name: str = "replay.rs") -> tuple[Outcome, str]:
    if shutil.which("rustc") is None:
        return Outcome.NOT_RUN, "no rustc on this machine"
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "replay")
        status, out = run(["rustc", "--edition", "2021", "--test", "-o", exe, name], d)
        if status != 0:
            return Outcome.ERROR, f"rustc failed\n{tail(out)}"
        status, out = run([exe], d)
    return by_status(status, out, 101, BUG)


RUNNERS = {".py": replay_py, ".c": replay_c, ".rs": replay_rs}
#: `replay.<ext>` (sequential, key `wp`) and `replay_<sem>.<ext>`, in this order.
REPLAYS = [f"replay{sem}{ext}" for sem in ("", "_wp", "_sc") for ext in (".py", ".c", ".rs")]


# Aggregation order: a reproduction wins, then errors, then not-run, then clean misses.
PRECEDENCE = [Outcome.REPRODUCED, Outcome.ERROR, Outcome.NOT_RUN, Outcome.NOT_REPRODUCED]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("run_dir", type=Path)
    args = ap.parse_args()
    d: Path = args.run_dir.resolve()
    if not d.is_dir():
        print(f"breeze-replay: no such directory {d}", file=sys.stderr)
        return 2
    present = [name for name in REPLAYS if (d / name).is_file()]
    if not present:
        print("breeze-replay: NOT RUN (no replay[_<sem>].py, .c or .rs)")
        return Outcome.NOT_RUN.value
    outcomes: list[Outcome] = []
    for name in present:
        outcome, detail = RUNNERS[Path(name).suffix](d, name)
        outcomes.append(outcome)
        print(f"{name}: {outcome.name.replace('_', ' ')}")
        if detail:
            print("  " + detail.replace("\n", "\n  "))
    best = min(outcomes, key=PRECEDENCE.index)
    why = "" if best in (Outcome.REPRODUCED, Outcome.NOT_REPRODUCED) else " (see above)"
    print(f"breeze-replay: {best.name.replace('_', ' ')}{why}")
    return best.value


if __name__ == "__main__":
    sys.exit(main())
