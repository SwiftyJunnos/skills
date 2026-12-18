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

"""scripts/oracle_pin.py: the C++ language folder it records, from the environment.

No Lean and no compiler: the entry names a compiler that does not exist, which the pin records
as UNKNOWN rather than failing.
Run: python3 skills/code-proof/tests/test_oracle_pin.py
"""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

PIN = Path(__file__).resolve().parents[1] / "scripts" / "oracle_pin.py"


class CxxLang(unittest.TestCase):
    def rules_folder(self, **env: str) -> str:
        """The Languages/<folder> the overlay for a C++ entry names, under ENV."""
        with tempfile.TemporaryDirectory() as d:
            entry = Path(d) / "entry.json"
            args = ["no-such-cxx-compiler", "-std=c++20", "-c", "a.cpp"]
            entry.write_text(json.dumps({"directory": d, "file": "a.cpp", "arguments": args}))
            out = Path(d) / "out"
            out.mkdir()
            base = {k: v for k, v in os.environ.items() if not k.endswith("_CXX_LANG")}
            subprocess.run(
                [sys.executable, str(PIN), str(entry), str(out), "a", "Release"],
                env={**base, **env},
                capture_output=True,
                text=True,
                check=True,
            )
            text = (out / "oracle.overlay.toml").read_text()
            return text.split("Languages/", 1)[1].split("/", 1)[0]

    def test_default(self) -> None:
        self.assertEqual(self.rules_folder(), "Cpp")

    def test_code_proof_name(self) -> None:
        self.assertEqual(self.rules_folder(CODE_PROOF_CXX_LANG="Cxx"), "Cxx")

    def test_pre_rename_name_still_read(self) -> None:
        self.assertEqual(self.rules_folder(ANTONY_CXX_LANG="Cxx"), "Cxx")
        both = {"CODE_PROOF_CXX_LANG": "Cpp", "ANTONY_CXX_LANG": "Cxx"}
        self.assertEqual(self.rules_folder(**both), "Cpp")


class Overlay(unittest.TestCase):
    def pin(self, args: list[str]) -> tuple[str, str]:
        """The overlay and oracle-modes.sh generated for a command line ARGS."""
        with tempfile.TemporaryDirectory() as d:
            entry = Path(d) / "entry.json"
            entry.write_text(json.dumps({"directory": d, "file": "a.cpp", "arguments": args}))
            out = Path(d) / "out"
            out.mkdir()
            subprocess.run(
                [sys.executable, str(PIN), str(entry), str(out), "a", "Release"],
                capture_output=True,
                text=True,
                check=True,
            )
            return (out / "oracle.overlay.toml").read_text(), (out / "oracle-modes.sh").read_text()

    def test_launcher_is_not_the_compiler(self) -> None:
        overlay, _ = self.pin(["ccache", "no-such-cxx-compiler", "-c", "a.cpp"])
        self.assertIn('compiler = "no-such-cxx-compiler"', overlay)
        self.assertIn('launcher = ["ccache"]', overlay)

    def test_env_assignment_is_not_the_compiler(self) -> None:
        overlay, _ = self.pin(["CCACHE_DIR=/x/ccache/cc", "ccache", "g++", "-c", "a.cpp"])
        self.assertIn('compiler = "g++"', overlay)
        self.assertNotIn('compiler = "CCACHE_DIR', overlay)

    def test_env_options_are_skipped(self) -> None:
        args = ["env", "-i", "-u", "FOO", "ccache", "aarch64-linux-gnu-g++", "-c", "a.cpp"]
        overlay, _ = self.pin(args)
        self.assertIn('compiler = "aarch64-linux-gnu-g++"', overlay)

    def test_launcher_options_and_custom_wrappers(self) -> None:
        cases = (
            (["nice", "-n", "10", "c++", "-c", "a.cpp"], "c++"),
            (["/usr/bin/time", "-p", "cc", "-c", "a.cpp"], "cc"),
            (["custom-wrapper", "c++", "-c", "a.cpp"], "c++"),
        )
        for args, want in cases:
            with self.subTest(args=args):
                overlay, _ = self.pin(args)
                self.assertIn(f'compiler = "{want}"', overlay)

    def test_no_compiler_fails(self) -> None:
        for args in (
            ["ccache"],
            ["ccache", "--version"],
            ["CCACHE_DIR=/tmp/cache", "ccache"],
            ["env", "-i"],
        ):
            with self.subTest(args=args), tempfile.TemporaryDirectory() as d:
                entry = Path(d) / "entry.json"
                entry.write_text(json.dumps({"directory": d, "file": "a.cpp", "arguments": args}))
                run = subprocess.run(
                    [sys.executable, str(PIN), str(entry), d, "a", "Release"],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertNotEqual(run.returncode, 0)
                self.assertIn("no compiler", run.stderr)

    def test_generated_text_matches_docs(self) -> None:
        overlay, modes = self.pin(["g++", "-c", "a.cpp"])
        self.assertIn("except the [implementation_defined] section", overlay)
        self.assertIn("investigate", modes)
        self.assertNotIn("Discard the program", modes)


if __name__ == "__main__":
    unittest.main()
