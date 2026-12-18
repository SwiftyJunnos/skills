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

"""The status wrapper's four-case exit contract; no Lean or network."""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
sys.path.insert(0, str(SCRIPTS))
import status  # noqa: E402 (importable only after the sys.path insert)


class StatusShell(unittest.TestCase):
    def check_case(self, obligations: str | None, log: str | None, expected: int) -> None:
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory) / "project"
            project.mkdir()
            if obligations is not None:
                (project / "obligations.toml").write_text(obligations)
            if log is not None:
                (project / "LOG.md").write_text(log)
            before = {p.name: p.read_bytes() for p in project.iterdir()}
            env = dict(os.environ, MEMGUARD_LOCK_DIR=str(Path(directory) / "slots"))
            reader = subprocess.run(
                [sys.executable, str(SCRIPTS / "status.py"), str(project), "--no-lean"],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            wrapper = subprocess.run(
                ["bash", str(SCRIPTS / "status.sh"), str(project)],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(reader.returncode, expected, reader.stderr)
            self.assertEqual(wrapper.returncode, reader.returncode, wrapper.stderr)
            self.assertIn(reader.stdout, wrapper.stdout)
            self.assertIn(reader.stderr, wrapper.stderr)
            self.assertIn("running (memguard slots):", wrapper.stdout)
            self.assertIn("log (last 5", wrapper.stdout)
            if log is None:
                self.assertIn("optional log unavailable", wrapper.stdout)
            else:
                self.assertNotIn("optional log unavailable", wrapper.stdout)
                if log:
                    self.assertIn("  " + log.strip(), wrapper.stdout)
            written = {
                "STATUS.md",
                "STATUS.json",
            }  # the wrapper's real run reports even an empty project
            after = {p.name: p.read_bytes() for p in project.iterdir() if p.name not in written}
            self.assertEqual(after, before)

    def test_valid_missing_log(self) -> None:
        self.check_case("", None, 0)

    def test_valid_empty_log(self) -> None:
        self.check_case("", "", 0)

    def test_missing_obligations_readable_log(self) -> None:
        self.check_case(None, "recent entry\n", 2)

    def test_malformed_obligations_readable_log(self) -> None:
        self.check_case("imports = [\n", "recent entry\n", 2)

    def default_dir_exit(self, layout: dict[str, str]) -> int:
        """status.sh's exit with no PROJECT_DIR, run in a checkout holding LAYOUT's files."""
        with tempfile.TemporaryDirectory() as directory:
            for rel, text in layout.items():
                (Path(directory) / rel).parent.mkdir(parents=True, exist_ok=True)
                (Path(directory) / rel).write_text(text)
            env = dict(os.environ, MEMGUARD_LOCK_DIR=str(Path(directory) / "slots"))
            return subprocess.run(
                ["bash", str(SCRIPTS / "status.sh")],
                env=env,
                cwd=directory,
                capture_output=True,
                text=True,
                check=False,
            ).returncode

    def test_default_dir_and_pre_rename_fallbacks(self) -> None:
        self.assertEqual(self.default_dir_exit({".code-proof/flight/obligations.toml": ""}), 0)
        self.assertEqual(self.default_dir_exit({".antony/flight/obligations.toml": ""}), 0)
        self.assertEqual(self.default_dir_exit({".lhl/obligations.toml": ""}), 0)
        self.assertEqual(self.default_dir_exit({}), 2)
        # The current layout wins over a pre-rename one (here malformed, which would exit 2).
        both = {
            ".code-proof/flight/obligations.toml": "",
            ".antony/flight/obligations.toml": "x = [",
        }
        self.assertEqual(self.default_dir_exit(both), 0)

    def test_survey_without_imports_still_writes_status(self) -> None:
        obligations = '[[fn]]\nname = "f"\ntheorem = "f_ok"\n'
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory)
            (project / "obligations.toml").write_text(obligations)
            run = subprocess.run(
                [sys.executable, str(SCRIPTS / "status.py"), str(project)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertTrue((project / "STATUS.md").is_file())
            data = json.loads((project / "STATUS.json").read_text())
            self.assertIn("unchecked", json.dumps(data))

    def test_starter_template_still_writes_status(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory)
            (project / "obligations.toml").write_text("imports = []\n")
            run = subprocess.run(
                [sys.executable, str(SCRIPTS / "status.py"), str(project)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertTrue((project / "STATUS.md").is_file())
            self.assertTrue((project / "STATUS.json").is_file())

    def test_own_label_names_the_checkout(self) -> None:
        for proj in ("repo/.code-proof/flight", "repo/.antony/flight", "repo/.lhl", "repo"):
            self.assertEqual(status.own_label(Path("/tmp") / proj), "repo", proj)


if __name__ == "__main__":
    unittest.main()
