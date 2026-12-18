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

"""Unit tests for `tools/muta_assist_audit.py`: node kinds in a seed program
are counted, and kinds no mutation operator touches are reported by name.
The C tree is hand built; no compiler runs. Standard library only.

    muta_assist_audit_test.py
"""

from __future__ import annotations

import os
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import muta_assist_audit as AUDIT  # noqa: E402


class Audit(unittest.TestCase):
    def write_seed(self, directory: str, text: str) -> str:
        path = os.path.join(directory, "seed.py")
        with open(path, "w") as f:
            f.write(text)
        return path

    def test_python_kinds_and_coverage(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            report = AUDIT.audit("Python", [self.write_seed(
                directory, "def f(x):\n    return x + 1 if x > 0 else -x\n")])
        self.assertIn("BinOp", report["covered"])
        self.assertIn("IfExp", report["covered"])
        self.assertIn("Load", report["structural"])

    def test_uncovered_operator_tokens_report(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            report = AUDIT.audit("Python", [self.write_seed(
                directory, "def f(x):\n    return +x\n\ndef g(x):\n    return x / 2\n")])
        self.assertIn("UAdd", report["uncovered"])
        self.assertIn("Div", report["uncovered"])

    def test_module_level_and_class_constructs_count(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            report = AUDIT.audit("Python", [self.write_seed(
                directory, "X = 1\n\nclass C:\n    pass\n\nasync def h():\n    pass\n")])
        self.assertIn("ClassDef", report["node_kinds"])
        self.assertIn("AsyncFunctionDef", report["node_kinds"])
        self.assertIn("Assign", report["node_kinds"])

    def test_clang_kinds_and_coverage(self) -> None:
        tree = {"inner": [{"kind": "FunctionDecl", "loc": {"file": "seed.cpp"},
                           "inner": [{"kind": "BinaryOperator"},
                                     {"kind": "SomeNewExpr"},
                                     {"kind": "IntegerLiteral"}]}]}
        with mock.patch.object(AUDIT.MUT, "clang_tree", return_value=tree):
            report = AUDIT.audit("Cpp", ["seed.cpp"])
        self.assertIn("BinaryOperator", report["covered"])
        self.assertEqual(report["uncovered"], ["SomeNewExpr"])
        self.assertIn("FunctionDecl", report["structural"])
        self.assertEqual(report["node_kinds"]["SomeNewExpr"], 1)

    def test_report_shape(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            report = AUDIT.audit("Python", [self.write_seed(directory, "def f():\n    return 1\n")])
        self.assertEqual(report["lang"], "Python")
        self.assertTrue(set(report["covered"]).isdisjoint(report["uncovered"]))


if __name__ == "__main__":
    unittest.main()
