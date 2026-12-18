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

"""Check Breeze's gate order without a Lean toolchain."""

import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, call, patch

import breeze_check

SOURCE = """\
import LHL.Interp.Entry
namespace Example
/-! ## Encoding -/
/-! ## Specification -/
/-! ## Proof -/
theorem example_ok : True := trivial
end Example
"""


class CheckOrderTests(unittest.TestCase):
    def setUp(self) -> None:
        self.directory = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.path = self.directory / "Verify.lean"
        self.path.write_text(SOURCE)
        self.root = self.directory / "lean"
        self.calls = Mock()
        self.add_mock("form", wraps=breeze_check.form)
        self.add_mock("frozen", wraps=breeze_check.frozen)
        self.add_mock("checkout_root", return_value=self.root)
        self.build = self.add_mock("build_library", return_value=breeze_check.Result(True, ""))
        self.lean = self.add_mock("lean", return_value=breeze_check.Result(True, ""))

    def add_mock(self, name: str, **kwargs: object) -> Mock:
        mocked = self.enterContext(patch.object(breeze_check, name, **kwargs))
        self.calls.attach_mock(mocked, name)
        return mocked

    def test_bad_form_does_not_reach_freeze_or_lean(self) -> None:
        source = "not a verification file\n"
        self.path.write_text(source)

        result = breeze_check.check(self.path)

        self.assertFalse(result.ok)
        self.assertTrue(result.line.startswith("FAIL form:"), result.line)
        self.assertEqual(self.calls.mock_calls, [call.form(source, "wp")])

    def test_missing_ledger_wins_even_without_a_lean_package(self) -> None:
        self.calls.checkout_root.side_effect = SystemExit("no Lean package")

        result = breeze_check.check(self.path)

        self.assertEqual(
            result, breeze_check.Result(False, "FAIL frozen: no LEDGER.md beside the file")
        )
        self.assertEqual(
            self.calls.mock_calls, [call.form(SOURCE, "wp"), call.frozen(self.path, SOURCE)]
        )

    def test_invalid_freeze_never_reaches_lean(self) -> None:
        ledger = breeze_check.ledger_of(self.path)
        for text, reason in (
            ("## Frozen\n", "has no `frozen: <sha256>` line"),
            (f"frozen: {'0' * 64}\n", "differs from the last recorded"),
        ):
            with self.subTest(reason=reason):
                ledger.write_text(text)
                self.calls.reset_mock()

                result = breeze_check.check(self.path)

                self.assertFalse(result.ok)
                self.assertTrue(result.line.startswith("FAIL frozen:"), result.line)
                self.assertIn(reason, result.line)
                self.assertEqual(
                    self.calls.mock_calls, [call.form(SOURCE, "wp"), call.frozen(self.path, SOURCE)]
                )

    def test_valid_freeze_runs_build_then_compiled_check(self) -> None:
        breeze_check.ledger_of(self.path).write_text(
            f"frozen: {breeze_check.frozen_hash(SOURCE)}\n"
        )
        failure = breeze_check.Result(False, "FAIL audit: rejected", "audit details")
        self.lean.return_value = failure

        result = breeze_check.check(self.path)

        self.assertIs(result, failure)
        self.assertEqual(
            self.calls.mock_calls,
            [
                call.form(SOURCE, "wp"),
                call.frozen(self.path, SOURCE),
                call.checkout_root(None),
                call.build_library(self.root, "wp"),
                call.lean(self.root, self.path, "Example", "example_ok", False, SOURCE, "wp"),
            ],
        )


if __name__ == "__main__":
    unittest.main()
