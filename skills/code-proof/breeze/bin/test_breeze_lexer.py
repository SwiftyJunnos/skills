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

"""Breeze's text gate without a Lean toolchain: the lexer behind `strip` reads Lean 4
source as Lean does, and `form` refuses what BREEZE.md forbids, with a `FAIL form`
line and never a traceback.

    python3 skills/code-proof/breeze/bin/test_breeze_lexer.py
"""

import re
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
SKILL = HERE.parent.parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(SKILL / "scripts"))
sys.path.insert(0, str(SKILL / "tests"))
import breeze_check  # noqa: E402  # ty: ignore[unresolved-import]  # sibling script
import lean_scan  # noqa: E402  # ty: ignore[unresolved-import]  # the scanner's twin lexer
from test_lean_scan import LEXER_CASES  # noqa: E402  # ty: ignore[unresolved-import]

code_of = breeze_check.strip  # (named apart from str.strip for the linter)

BASE = """\
import LHL.Interp.Entry
namespace Example
/-! ## Encoding -/
def prog := 1
/-! ## Specification -/
def spec := 2
/-! ## Proof -/
{proof}
theorem example_ok : True := trivial
end Example
"""


def sorry_lines(code: str) -> list[int]:
    return [k + 1 for k, ln in enumerate(code.split("\n")) if re.search(r"\bsorry\b", ln)]


class LexerTests(unittest.TestCase):
    def test_lean_lexer_cases(self) -> None:
        """Every line Lean reads `sorry` on stays code; no other line keeps one."""
        for src, want, why in LEXER_CASES:
            with self.subTest(why):
                code = code_of(src)
                if "dbg_trace" in src:  # read as the term; the form gate refuses it either way
                    self.assertIn("dbg_trace", code)
                else:
                    self.assertEqual(sorry_lines(code), want)

    def test_same_lexer_as_lean_scan(self) -> None:
        corpus = [src for src, _, _ in LEXER_CASES] + [
            'def «a"» := r##"x"#"## ++ s!"{ \'}\' }" -- c\n/- /- -/ -/ x',
            'throwErrorAt stx "{ "/-" }"\ntrace[Meta.debug] "{ \'\\"\' }"',
        ]
        for src in corpus:
            _, ambiguous = lean_scan.lex(src)
            for chosen in ({}, dict.fromkeys(ambiguous, False)):
                self.assertEqual(breeze_check.lex(src, chosen), lean_scan.lex(src, chosen), src)

    def test_hole_code_is_kept_and_string_text_blanked(self) -> None:
        code = code_of('def s := s!"text{ IO.println "x" }more"')
        self.assertIn("IO.println", code)
        self.assertNotIn("text", code)
        self.assertNotIn("more", code)
        self.assertEqual(len(code), len('def s := s!"text{ IO.println "x" }more"'))

    def test_plain_string_brace_is_text(self) -> None:
        code = code_of('def s := "{ -- " ; theorem t : True := sorry')
        self.assertEqual(sorry_lines(code), [1])


class FormTests(unittest.TestCase):
    def fail_line(self, src: str) -> str:
        r = breeze_check.form(src)
        self.assertIsInstance(r, breeze_check.Result, src)
        assert isinstance(r, breeze_check.Result)
        self.assertFalse(r.ok)
        self.assertTrue(r.line.startswith("FAIL form: "), r.line)
        return r.line

    def test_base_passes(self) -> None:
        self.assertEqual(breeze_check.form(BASE.format(proof="")), ("Example", "example_ok", False))

    def test_qualified_and_escaped_names_are_refused(self) -> None:
        for use in (
            "_root_.IO.println",
            "«IO».println",
            "_root_.«System».FilePath",
            "«_root_».Lean.Name",
            "_root_.Lean.Name",
            "«Lean».Name",
        ):
            with self.subTest(use):
                self.assertIn(
                    "not allowed in the file", self.fail_line(BASE.format(proof=f"#check {use}"))
                )

    def test_proof_gaps_are_refused_after_the_freeze(self) -> None:
        for proof in (
            "theorem gap : 1 = 1 := sorry",
            "theorem gap : 1 = 1 := sorryAx _",
            "theorem gap : 1 = 1 := by admit",
            "theorem gap : 1 = 1 := by native_decide",
            "axiom gap : False",
            "theorem gap : 1 = 1 := _root_.sorryAx _",
            'def d : Nat := dbg_trace "x"; 1',
        ):
            with self.subTest(proof):
                self.assertIn("not allowed in the file", self.fail_line(BASE.format(proof=proof)))

    def test_namespace_after_the_specification(self) -> None:
        src = (
            "import LHL.Interp.Entry\n/-! ## Encoding -/\n/-! ## Specification -/\n"
            "/-! ## Proof -/\nnamespace Example\ndef prog := 1\ndef spec := 2\n"
            "theorem example_ok : True := trivial\nend Example\n"
        )
        self.assertIn("frozen region", self.fail_line(src))

    def test_no_section_after_the_specification(self) -> None:
        src = BASE.format(proof="").replace("/-! ## Proof -/\n", "")
        self.assertIn("`/-! ## Proof`", self.fail_line(src))

    def test_escaped_names_that_are_not_plain_parts_name_nothing(self) -> None:
        """`«text" /- IO data»` and `«IO.println»` are one name part each, not `IO`."""
        for proof in (
            'def «text" /- IO data» := 1',
            "def «IO.println» : Nat := 1\n#check «IO.println»",
            "def «my macro» := 1",
            "def «IO!» : Nat := 1\n#check «IO!»",
            "def «IO?» : Nat := 1\n#check «IO?»",
            "def «Lean!» : Nat := 1\n#check «Lean!»",
            "def «System?» : Nat := 1\n#check «System?»",
        ):
            with self.subTest(proof):
                r = breeze_check.form(BASE.format(proof=proof))
                self.assertEqual(r, ("Example", "example_ok", False), getattr(r, "line", r))

    def test_section_headers_inside_comments_and_strings_do_not_count(self) -> None:
        commented = BASE.format(proof="").replace(
            "/-! ## Proof -/\n", "/- The following is a sample header\n/-! ## Proof -/\n-/\n"
        )
        self.assertIn("`/-! ## Proof`", self.fail_line(commented))
        stringed = BASE.format(proof="").replace(
            "/-! ## Proof -/\n", 'def s := "\n/-! ## Proof -/\n"\n'
        )
        self.assertIn("`/-! ## Proof`", self.fail_line(stringed))
        # The freeze ends at the real header, not at the decoy in the comment above it.
        decoy = BASE.format(proof="").replace(
            "/-! ## Specification -/\n", "/-! ## Specification -/\n/-\n/-! ## Proof -/\n-/\n"
        )
        region = breeze_check.frozen_region(decoy)
        self.assertTrue(region.endswith("def spec := 2\n"), region)

    def test_lexer_desync_cannot_hide_code_from_the_form_gate(self) -> None:
        for hide in (
            '/--/ " -/\ndef q := "/-"\n#eval 1\n-- -/',
            "/-/- -/\n#eval 1",
            'def q := s!"{ "/-" }"\n#eval 1\n-- -/',
            'def b := !\'"\'\ndef q := "/-"\n#eval 1\n-- -/',
            "def q := s!" + " " * 80 + '"{ "/-" }"\n#eval 1\n-- -/',
            'def q := s!"{s!"{ "/-" }"}"\n#eval 1\n-- -/',
            '#check Macro.trace[«example test»] "{ "/-" }"\n#eval 1\n-- -/',
        ):
            with self.subTest(hide):
                self.assertIn("`#eval`", self.fail_line(BASE.format(proof=hide)))

    def test_worked_examples_pass_the_form_gate(self) -> None:
        runs = sorted((HERE.parent / "examples").rglob("Verify*.lean"))
        runs += sorted((HERE.parent / "demo").rglob("Verify*.lean"))
        self.assertTrue(runs)
        for p in runs:
            with self.subTest(str(p)):
                sem = breeze_check.semantics_of(p)
                assert sem is not None
                r = breeze_check.form(p.read_text(), sem)
                self.assertIsInstance(r, tuple, getattr(r, "line", r))


if __name__ == "__main__":
    unittest.main()
