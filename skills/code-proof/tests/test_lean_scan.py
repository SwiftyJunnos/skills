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

"""Self-test for scripts/lean_scan.py: python3 skills/code-proof/tests/test_lean_scan.py"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SCAN = Path(__file__).resolve().parent.parent / "scripts" / "lean_scan.py"
#: Lean 4 lexer cases: (source, lines where `sorry` is code, why). Each was checked with
#: `lean --stdin` (Lean 4.35): the listed lines are the ones Lean reports `sorry` on. Rerun
#: that check with CODE_PROOF_LIVE_LEAN=1. breeze/bin/test_breeze_lexer.py reuses them.
LEXER_CASES = [
    (
        '/--/ " -/\ndef s := "/-"\ntheorem t : True := sorry\n-- -/\n',
        [3],
        "`/--` is a three-character opener: `/--/` is an open doc comment",
    ),
    (
        "/-! doc -/\n/-!/ -/\ntheorem t : True := sorry\n",
        [3],
        "`/-!/` is an open module doc",
    ),
    (
        "/-/- -/\ntheorem t : True := sorry\n",
        [2],
        "`/-/-` nests once: the character after `/-` is skipped",
    ),
    (
        'def s := s!"{ "/-" }"\ntheorem t : True := sorry\n-- -/\n',
        [2],
        "a string inside an interpolation hole",
    ),
    (
        'import Lean\ndef s := m!"{ (1, 2).1 } {"/-"}"\ntheorem t : True := sorry\n-- -/\n',
        [3],
        "m! with two holes",
    ),
    (
        'def s := s!"{ ({ fst := 1, snd := "/-" } : Nat × String).2 }"\n'
        "theorem t : True := sorry\n-- -/\n",
        [2],
        "braces nested in a hole",
    ),
    (
        'def s := f!"{ s!"{ "/-" }" }"\ntheorem t : True := sorry\n-- -/\n',
        [2],
        "an interpolated string in a hole",
    ),
    (
        'def x : Nat := dbg_trace "{ "/-" }"; 1\ntheorem t : True := sorry\n-- -/\n',
        [2],
        "term `dbg_trace` interpolates",
    ),
    (
        'example : True := by dbg_trace "{ -- "; exact sorry\n',
        [1],
        "tactic `dbg_trace` takes a plain string",
    ),
    (
        'def b := !\'"\'\ndef q := "/-"\ntheorem t : True := sorry\n-- -/\n',
        [3],
        "`!` before a char literal is a token, not part of a name",
    ),
    (
        'def c := 0x1\'"\'\ndef q := "/-"\ntheorem t : True := sorry\n-- -/\n',
        [3],
        "a char literal right after a hex numeral",
    ),
    ("def f' := 1\n#check f'\ntheorem t : True := sorry\n", [3], "`'` continues a name"),
    (
        "def d := s!" + " " * 80 + '"{ "/-" }"\ntheorem t : True := sorry\n-- -/\n',
        [2],
        "any amount of space between `s!` and its string",
    ),
    (
        'def d := s!"{s!"{ "/-" }"}"\ntheorem t : True := sorry\n-- -/\n',
        [2],
        "`s!` right after a hole's `{`",
    ),
    (
        '#check Macro.trace[«example test»] "{ "/-" }"\ntheorem t : True := sorry\n-- -/\n',
        [2],
        "`trace[«a b»]`: a class name with a space",
    ),
    (
        "import Lean\ndef d : Lean.CoreM Unit :=\n"
        '  logNamedWarning lean.unknownIdentifier "{ "/-" }"\n'
        "theorem t : True := sorry\n-- -/\n",
        [4],
        "`logNamedWarning ident`",
    ),
    (
        "import Lean\nopen Lean in\ndef d (stx : Syntax) : CoreM Unit :=\n"
        '  logNamedErrorAt stx[0] lean.unknownIdentifier "{ "/-" }"\n'
        "theorem t : True := sorry\n-- -/\n",
        [5],
        "`logNamedErrorAt term ident`",
    ),
    (
        "import Lean\nopen Lean in\ndef d (stx : Syntax) : CoreM Unit :=\n"
        '  throwErrorAt (stx) "{ "/-" }"\n'
        "theorem t : True := sorry\n-- -/\n",
        [5],
        "`throwErrorAt (term)`",
    ),
    (
        "import Lean\nopen Lean in\ndef d (stx : Syntax) : CoreM Unit :=\n"
        '  throwErrorAt (stx, stx).1 "{ "/-" }"\n'
        "theorem t : True := sorry\n-- -/\n",
        [5],
        "`throwErrorAt (term).1` projection",
    ),
    (
        "import Lean\nopen Lean in\ndef d (stx : Syntax) : CoreM Unit :=\n"
        '  logNamedWarningAt (stx, stx).1 lean.unknownIdentifier "{ "/-" }"\n'
        "theorem t : True := sorry\n-- -/\n",
        [5],
        "`logNamedWarningAt (term).1 ident` projection",
    ),
    (
        'def d : Nat := dbg_trace "{ "/-" }"; 1\n'
        'example : True := by dbg_trace "{ /- "; exact trivial\n'
        "theorem t : True := sorry\n",
        [3],
        "a term `dbg_trace` and a tactic one in the same file",
    ),
]
PAT = r"\b(sorry|axiom|native_decide|macro_rules)\b"
CASES = [  # (source, expected hit lines)
    ("theorem t : True := sorry\n", [1]),
    ("-- uses no axiom\ntheorem t : True := trivial\n", []),
    ("/-- Doc: never native_decide here. -/\ntheorem t : True := trivial\n", []),
    ("/-! Module doc\n  mentions axiom\n-/\naxiom a : False\n", [4]),
    ("/- outer /- nested axiom -/ still comment sorry -/\ndef x := 1\n", []),
    ('def s := "-- not a comment" ; theorem t : True := sorry\n', [1]),
    ('def s := "axiom in a string"\n', [1]),
    ("def c := '-'\ntheorem t : True := sorry -- trailing\n", [2]),
    ("theorem t' : True := by\n  trivial -- sorry later\n", []),
    ("macro_rules | `(x) => `(y)\n", [1]),
    ('def s := "{ -- not a hole" ; theorem t : True := sorry\n', [1]),
    ('def s := r#""/-"# ; theorem t : True := sorry\n', [1]),
    ('def «a"» := 1 ; theorem t : True := sorry\n', [1]),
] + [(src, want) for src, want, _ in LEXER_CASES]


def main() -> None:
    bad = 0
    for src, want in CASES:
        with tempfile.TemporaryDirectory() as d:
            Path(d, "A.lean").write_text(src)
            Path(d, ".lake").mkdir()
            Path(d, ".lake", "B.lean").write_text("axiom ignored : False\n")
            r = subprocess.run([sys.executable, str(SCAN), PAT, d], capture_output=True, text=True)
            got = [int(ln.split(":")[1]) for ln in r.stdout.splitlines()]
            if got != want or r.returncode != (1 if want else 0):
                bad += 1
                print(
                    f"FAIL {src!r}: want {want}, got {got} (rc {r.returncode})\n"
                    f"{r.stdout}{r.stderr}"
                )
    with tempfile.TemporaryDirectory() as d:  # --exclude
        Path(d, "pinned").mkdir()
        Path(d, "pinned", "C.lean").write_text("theorem p : True := sorry\n")
        r = subprocess.run(
            [sys.executable, str(SCAN), PAT, d, "--exclude", "./pinned/C.lean"],
            capture_output=True,
            text=True,
        )
        if r.returncode != 0:
            bad += 1
            print(f"FAIL --exclude: rc {r.returncode}\n{r.stdout}")
    if os.environ.get("CODE_PROOF_LIVE_LEAN") == "1" and shutil.which("lean"):
        for src, want, why in LEXER_CASES:
            r = subprocess.run(["lean", "--stdin"], input=src, capture_output=True, text=True)
            got = sorted(
                {
                    int(ln.split(":")[1])
                    for ln in (r.stdout + r.stderr).splitlines()
                    if ln.startswith("<stdin>:") and "sorry" in ln
                }
            )
            if got != want:
                bad += 1
                print(f"FAIL live lean ({why}): want {want}, got {got}")
    with tempfile.TemporaryDirectory() as d:  # past 64 readings the file is a hit
        Path(d, "A.lean").write_text('example : True := by dbg_trace "{ }"; trivial\n' * 7)
        r = subprocess.run([sys.executable, str(SCAN), PAT, d], capture_output=True, text=True)
        if r.returncode != 1 or "too many dbg_trace strings" not in r.stdout:
            bad += 1
            print(f"FAIL too many dbg_trace readings: rc {r.returncode}\n{r.stdout}")
    print("lean_scan: OK" if not bad else f"lean_scan: {bad} FAILED")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
