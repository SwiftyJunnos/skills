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

"""Exercise the Bash/awk comparator without running either subject."""

import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Final

TOOL: Final = Path(__file__).resolve().with_name("difftest-compare")


class ComparisonCountTests(unittest.TestCase):
    def compare(self, native: str, encoded: str, total: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "native.txt").write_text(native)
            (root / "encoded.txt").write_text(encoded)
            return subprocess.run(
                ["bash", str(TOOL), "synthetic", "native.txt", "encoded.txt", total],
                cwd=root,
                text=True,
                capture_output=True,
                timeout=5,
                check=False,
            )

    def test_invalid_total_has_no_comparison_summary(self) -> None:
        row = "[0] => 7\n"
        for total in (
            "",
            "word",
            "nan",
            "1.5",
            "-1",
            "1e0",
            "9007199254740992",
            "9223372036854775808",
        ):
            with self.subTest(total=total):
                result = self.compare(row, row, total)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertIn("TOTAL must be a decimal integer", result.stderr)

    def test_maximum_total_reports_exact_deficit(self) -> None:
        row = "[0] => 7\n"
        result = self.compare(row, row, "9007199254740991")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("9007199254740990 failed to run, of 9007199254740991 inputs", result.stdout)
        self.assertIn("expected 9007199254740991 input occurrences, observed 1", result.stderr)

    def test_leading_zeros_are_decimal(self) -> None:
        row = "[0] => 7\n"
        result = self.compare(row * 8, row * 8, "0008")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("8 agreed, 0 disagreed, 0 failed to run, of 8 inputs", result.stdout)

    def assert_comparison(
        self,
        cases: str,
        native: str,
        encoded: str,
        status: int,
        counts: tuple[int, int, int],
        *,
        observed: int | None = None,
    ) -> None:
        # Count input occurrences independently, using the callers' non-comment line rule.
        total = sum(not line.startswith("#") for line in cases.splitlines())
        result = self.compare(native, encoded, str(total))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, status, output)
        ok, bad, failed = counts
        self.assertIn(f"{ok} agreed, {bad} disagreed, {failed} failed to run", result.stdout)
        if observed is None:
            self.assertIn(f"of {total} inputs", result.stdout)
        else:
            self.assertIn(f"expected {total} input occurrences, observed {observed}", result.stderr)
            if observed > total:
                self.assertNotIn(f"of {total} inputs", result.stdout)
                self.assertIn(f"{observed - total} excess", result.stdout)

    def test_exact_distinct_pairs(self) -> None:
        rows = "[0] => 7\n[1] => 9\n"
        self.assert_comparison("0\n1\n", rows, rows, 0, (2, 0, 0))

    def test_extra_distinct_pairs(self) -> None:
        rows = "[0] => 7\n[1] => 9\n"
        self.assert_comparison("0\n", rows, rows, 2, (2, 0, 0), observed=2)

    def test_pairs_with_zero_expected(self) -> None:
        rows = "[0] => 7\n[1] => 9\n"
        self.assert_comparison("# no cases\n", rows, rows, 2, (2, 0, 0), observed=2)

    def test_missing_expected_pair(self) -> None:
        rows = "[0] => 7\n[1] => 9\n"
        self.assert_comparison("0\n1\n2\n", rows, rows, 2, (2, 0, 1), observed=2)

    def test_expected_balanced_repetition(self) -> None:
        rows = "[0] => 7\n[0] => 7\n"
        self.assert_comparison("0\n0\n", rows, rows, 0, (2, 0, 0))

    def test_excess_balanced_repetition(self) -> None:
        rows = "[0] => 7\n[0] => 7\n"
        self.assert_comparison("0\n", rows, rows, 2, (2, 0, 0), observed=2)

    def test_equal_count_does_not_check_expected_keys(self) -> None:
        # TOTAL alone cannot tell that the key 1 never appeared.
        rows = "[0] => 7\n[0] => 7\n"
        self.assert_comparison("0\n1\n", rows, rows, 0, (2, 0, 0))

    def test_extra_native_side(self) -> None:
        self.assert_comparison(
            "0\n", "[0] => 7\n[1] => 9\n", "[0] => 7\n", 2, (1, 0, 1), observed=2
        )

    def test_extra_encoded_side(self) -> None:
        self.assert_comparison(
            "0\n", "[0] => 7\n", "[0] => 7\n[1] => 9\n", 2, (1, 0, 1), observed=2
        )

    def test_matching_stray_text_is_not_agreement(self) -> None:
        for row in ("stray\n", "0] => 7\n"):
            with self.subTest(row=row):
                self.assert_comparison("0\n", row, row, 2, (0, 0, 1))

    def test_matching_empty_result_is_not_agreement(self) -> None:
        for row in ("[0] => \n", "[0] =>  \t\n"):
            with self.subTest(row=row):
                self.assert_comparison("0\n", row, row, 2, (0, 0, 1))

    def test_no_output_with_expected_case(self) -> None:
        self.assert_comparison("0\n", "", "", 2, (0, 0, 1), observed=0)

    def test_genuine_disagreement(self) -> None:
        self.assert_comparison("0\n", "[0] => 7\n", "[0] => 8\n", 1, (0, 1, 0))
        self.assert_comparison(
            "0\n", "[0] => 7\n[1] => 9\n", "[0] => 8\n[1] => 9\n", 1, (1, 1, 0), observed=2
        )

    def test_exact_empty_zero_cardinality(self) -> None:
        self.assert_comparison("# no cases\n", "", "", 0, (0, 0, 0))

    def test_missing_files_fail_even_with_zero_total(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            proc = subprocess.run(
                ["bash", str(TOOL), "synthetic", "nope1", "nope2", "0"],
                cwd=directory,
                text=True,
                capture_output=True,
                timeout=5,
                check=False,
            )
        self.assertEqual(proc.returncode, 2)
        self.assertIn("cannot read", proc.stderr)

    def test_comma_results_do_not_collide(self) -> None:
        # Repeated input: "a,b" + "c" must not equal "a" + "b,c".
        native = "[0] => a,b\n[0] => c\n"
        lean = "[0] => a\n[0] => b,c\n"
        self.assertEqual(self.compare(native, lean, "2").returncode, 1)

    def test_ascii_fs_in_results_does_not_collide(self) -> None:
        native = "[0] => a\x1cb\n[0] => c\n"
        lean = "[0] => a\n[0] => b\x1cc\n"
        self.assertEqual(self.compare(native, lean, "2").returncode, 1)
        self.assertEqual(self.compare(native, native, "2").returncode, 0)


if __name__ == "__main__":
    unittest.main()
