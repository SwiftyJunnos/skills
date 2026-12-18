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

"""Tests for the native-run checks (`examples/*/difftest/run.sh`, `bin/difftest-compare`):
no sanitizers, a native run that never starts, an unpaired Lean result, a missing
native result, a real disagreement, and the honest controls. Needs the built
library (`lake build`) and a C compiler.

    bin/test_difftest.py

Exit codes: 0 all pass, 1 some fail.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Final

BREEZE: Final = Path(__file__).resolve().parent.parent


def sandbox(name: str, tmp: Path) -> Path:
    """A copy of one example laid out as `<tmp>/examples/<name>`, with the real
    `lean/` and `bin/` linked beside it. Returns the copy's `difftest/run.sh`."""
    (tmp / "examples").mkdir(parents=True, exist_ok=True)
    for d in ("lean", "bin"):
        if not (tmp / d).exists():
            (tmp / d).symlink_to(BREEZE / d)
    dest = tmp / "examples" / name
    shutil.copytree(BREEZE / "examples" / name, dest, ignore=shutil.ignore_patterns("__pycache__"))
    return dest / "difftest" / "run.sh"


def run(script: Path, env: dict[str, str] | None = None) -> tuple[int, str]:
    p = subprocess.run(
        ["/bin/bash", str(script)],
        capture_output=True,
        text=True,
        env={**os.environ, **(env or {})},
        timeout=600,
    )
    return p.returncode, p.stdout + p.stderr


def cc_wrapper(tmp: Path, body: str) -> dict[str, str]:
    """A `cc` first on PATH that runs `body` (bash) before the real cc."""
    real = shutil.which("cc")
    w = tmp / "wrap"
    w.mkdir()
    (w / "cc").write_text(f'#!/bin/bash\n{body}\nexec "{real}" "$@"\n')
    (w / "cc").chmod(0o755)
    return {"PATH": f"{w}:{os.environ['PATH']}"}


def t_controls(tmp: Path) -> str | None:
    for name in ("max3-python", "argmax-rust", "sum-c"):
        rc, out = run(sandbox(name, tmp / name))
        if rc != 0 or " 0 disagreed, 0 failed to run" not in out:
            return f"{name}: rc={rc}\n{out}"
    return None


def t_no_sanitizers(tmp: Path) -> str | None:
    env = cc_wrapper(tmp, "for x; do [[ $x != -fsanitize=* ]] || exit 1; done")
    rc, out = run(sandbox("sum-c", tmp), env)
    # The overread cannot be checked without ASan. Report the skip before any
    # comparison; check_examples.py treats rc 3 as not checkable here.
    if (
        rc != 3
        or "sanitizers unavailable" not in out
        or "not checkable here" not in out
        or " agreed," in out
        or "unbound" in out
    ):
        return f"rc={rc}\n{out}"
    return None


def t_native_never_starts(tmp: Path) -> str | None:
    real = shutil.which("cc")
    w = tmp / "wrap"
    w.mkdir()
    (w / "cc").write_text(
        f'#!/bin/bash\n"{real}" "$@"; rc=$?\nprev=\n'
        'for x; do [[ $prev == -o && $(basename "$x") == driver ]] '
        '&& chmod a-x "$x"; prev=$x; done\nexit $rc\n'
    )
    (w / "cc").chmod(0o755)
    rc, out = run(sandbox("sum-c", tmp), {"PATH": f"{w}:{os.environ['PATH']}"})
    if rc != 2 or " 0 agreed," not in out or "31 failed to run" not in out:
        return f"rc={rc}\n{out}"
    return None


def t_lean_only(tmp: Path) -> str | None:
    s = sandbox("max3-python", tmp)
    with open(s.parent / "Run.lean", "a") as f:
        f.write('\n#eval IO.println "[999 0 0] => -1"\n')
    rc, out = run(s)
    if rc != 2 or "1 failed to run" not in out or "97 agreed" not in out:
        return f"rc={rc}\n{out}"
    return None


def t_native_missing_line(tmp: Path) -> str | None:
    s = sandbox("max3-python", tmp)
    d = s.parent / "driver.py"
    d.write_text(
        d.read_text().replace(
            '    print(f"[',
            '    if args[0] == 0 and args[1:] == [0, 1]:\n        continue\n    print(f"[',
            1,
        )
    )
    rc, out = run(s)
    if rc != 2 or "1 failed to run" not in out or "0 disagreed" not in out:
        return f"rc={rc}\n{out}"
    return None


def t_python_crash(tmp: Path) -> str | None:
    s = sandbox("max3-python", tmp)
    d = s.parent / "driver.py"
    d.write_text("import sys\nprint('[0 0 0] => 0')\nsys.exit(3)\n")
    rc, out = run(s)
    if rc != 2 or "1 agreed" not in out or "96 failed to run" not in out:
        return f"rc={rc}\n{out}"
    return None


def t_disagree(tmp: Path) -> str | None:
    s = sandbox("max3-python", tmp)
    d = s.parent / "driver.py"
    d.write_text(d.read_text().replace("res = str(max3(*args))", "res = str(min(args))"))
    rc, out = run(s)
    if rc != 1 or "disagreed" not in out or " 0 disagreed" in out:
        return f"rc={rc}\n{out}"
    return None


TESTS = [
    t_controls,
    t_no_sanitizers,
    t_native_never_starts,
    t_lean_only,
    t_native_missing_line,
    t_python_crash,
    t_disagree,
]


def main() -> int:
    bad = 0
    for t in TESTS:
        with tempfile.TemporaryDirectory() as d:
            msg = t(Path(d))
        print(("PASS " if msg is None else "FAIL ") + t.__name__)
        if msg:
            bad += 1
            print(msg)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
