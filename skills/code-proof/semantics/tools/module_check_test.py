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

"""Unit tests of tools/module_check.py (which `.lean` files are modules).

    module_check_test.py

Standard library and git; no Lean.
"""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import module_check as M  # noqa: E402


class ModuleHeader(unittest.TestCase):
    def test_a_module_header(self):
        self.assertTrue(M.is_module("module\n\npublic import Core\n"))

    def test_after_comments_and_blank_lines(self):
        text = "-- a licence line\n\n/- a block\n   comment -/\n/-! a doc -/\n  module\nimport A\n"
        self.assertTrue(M.is_module(text))

    def test_nested_block_comments(self):
        self.assertTrue(M.is_module("/- outer /- inner -/ still outer -/\nmodule\n"))

    def test_a_module_line_after_the_header_does_not_count(self):
        self.assertFalse(M.is_module("import Core\n\nmodule\n"))

    def test_a_module_line_inside_a_comment_does_not_count(self):
        self.assertFalse(M.is_module("/-\nmodule\n-/\nimport Core\n"))
        self.assertFalse(M.is_module("/-- doc\nmodule\n-/\ndef x := 1\n"))

    def test_code_after_a_comment_on_the_same_line(self):
        self.assertFalse(M.is_module("/- c -/ import Core\nmodule\n"))
        self.assertTrue(M.is_module("/- c -/ module\n"))

    def test_only_the_exact_word(self):
        self.assertFalse(M.is_module("modules\n"))
        self.assertFalse(M.is_module("module Foo\n"))
        self.assertTrue(M.is_module("module -- the module system\n"))

    def test_a_comment_splits_a_word(self):
        self.assertFalse(M.is_module("mod/- c -/ule\n"))
        self.assertFalse(M.is_module("mod-- c\n"))

    def test_file_names_with_spaces(self):
        with tempfile.TemporaryDirectory() as d:
            subprocess.run(["git", "init", "-q", d], check=True)
            for name, text in (("A B.lean", "module\n"), ("C D.lean", "import A\n")):
                with open(os.path.join(d, name), "w") as f:
                    f.write(text)
            subprocess.run(["git", "-C", d, "add", "-A"], check=True)
            p = subprocess.run(
                [sys.executable, os.path.join(HERE, "module_check.py")],
                cwd=d,
                capture_output=True,
                text=True,
            )
        self.assertEqual(p.returncode, 1)
        self.assertEqual(p.stdout, "C D.lean\n")

    def test_empty_and_comment_only_files(self):
        self.assertFalse(M.is_module(""))
        self.assertFalse(M.is_module("-- only a comment\n"))


if __name__ == "__main__":
    unittest.main()
