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

"""commit-check.sh must reject bad refs and empty ranges before printing OK."""

import subprocess
import tempfile
import unittest
from pathlib import Path

SKILL = Path(__file__).resolve().parents[1]
SCRIPT = SKILL / "scripts" / "commit-check.sh"
MEMGUARD = SKILL / "scripts" / "memguard.sh"


def git(repo: Path, *args: str) -> None:
    subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True)


class CommitCheckTests(unittest.TestCase):
    def setUp(self) -> None:
        self.repo = Path(self.enterContext(tempfile.TemporaryDirectory()))
        git(self.repo, "init", "-q")
        git(self.repo, "config", "user.email", "t@example.com")
        git(self.repo, "config", "user.name", "t")
        (self.repo / ".lake" / "packages").mkdir(parents=True)
        (self.repo / "f").write_text("x")
        git(self.repo, "add", "f")
        git(self.repo, "commit", "-qm", "one")

    def run_check(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["bash", str(SCRIPT), str(self.repo), *args],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )

    def test_nonexistent_base_fails(self) -> None:
        proc = self.run_check("no-such-ref")
        self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
        self.assertNotIn("COMMIT-CHECK OK", proc.stdout)

    def test_nonexistent_head_fails(self) -> None:
        proc = self.run_check("HEAD", "no-such-ref")
        self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)

    def test_empty_range_fails(self) -> None:
        proc = self.run_check("HEAD")
        self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
        self.assertNotIn("COMMIT-CHECK OK", proc.stdout)


class MemguardMessageTests(unittest.TestCase):
    def test_oom_messages_mention_slots(self) -> None:
        text = MEMGUARD.read_text()
        for line in text.splitlines():
            if line.lstrip().startswith(("137)", "143)")):
                self.assertIn("MEMGUARD_SLOTS", line)

    def test_proofs_example_lowers_slots(self) -> None:
        text = (SKILL / "references" / "proofs.md").read_text()
        for line in text.splitlines():
            if "memguard.sh -m 40G" in line:
                self.assertIn("MEMGUARD_SLOTS=1", line)


if __name__ == "__main__":
    unittest.main()
