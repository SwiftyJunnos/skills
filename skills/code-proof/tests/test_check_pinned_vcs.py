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

"""The gate's "pinned challenge unchanged" step (templates/project/check.sh) in git, in
Sapling, and outside both: a changed or untracked challenge fails, a committed one passes,
and no checkout at all fails instead of passing unchecked.

    python3 skills/code-proof/tests/test_check_pinned_vcs.py

The step is cut out of the template and run alone; `sl` is a stub (a real `sl` is also
tried when one is installed).
"""

import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

CHECK = Path(__file__).resolve().parent.parent / "templates" / "project" / "check.sh"
CHALLENGE = "pinned/Pinned/Challenge.lean"
GIT_ENV = {
    "GIT_AUTHOR_NAME": "t",
    "GIT_AUTHOR_EMAIL": "t@example.com",
    "GIT_COMMITTER_NAME": "t",
    "GIT_COMMITTER_EMAIL": "t@example.com",
    "GIT_CONFIG_GLOBAL": os.devnull,
    "GIT_CONFIG_NOSYSTEM": "1",
}


def step_script() -> str:
    """The step's lines, from its header to the next step."""
    lines = CHECK.read_text().splitlines()
    start = next(i for i, ln in enumerate(lines) if ln.startswith('step "pinned challenge'))
    end = next(i for i in range(start + 1, len(lines)) if lines[i].startswith("step "))
    return "\n".join(["failed=0", *lines[start + 1 : end], 'echo "failed=$failed"']) + "\n"


class PinnedChallengeStep(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(self.enterContext(tempfile.TemporaryDirectory(ignore_cleanup_errors=True)))
        self.proj = self.tmp / "repo" / "proj"
        (self.proj / "pinned" / "Pinned").mkdir(parents=True)
        self.bin = self.tmp / "bin"
        self.bin.mkdir()
        self.env = os.environ | GIT_ENV

    def run_step(self, path: str | None = None) -> tuple[bool, str]:
        env = self.env | ({"PATH": path} if path else {})
        r = subprocess.run(
            ["bash", "-c", step_script()],
            cwd=self.proj,
            env=env,
            capture_output=True,
            text=True,
            check=True,
        )
        return r.stdout.rstrip().endswith("failed=1"), r.stdout

    def write_challenge(self, text: str = "theorem Pinned.t : True := trivial\n") -> None:
        (self.proj / CHALLENGE).write_text(text)

    def git(self, *args: str) -> None:
        subprocess.run(
            ["git", *args], cwd=self.tmp / "repo", env=self.env, check=True, capture_output=True
        )

    def test_git(self) -> None:
        self.git("init", "-q")
        self.assertFalse(self.run_step()[0], "no challenge yet")
        self.write_challenge()
        failed, out = self.run_step()
        self.assertTrue(failed, "an untracked challenge is not the owner's")
        self.assertIn("?? ", out)
        self.git("add", "-A")
        self.git("commit", "-qm", "challenge")
        self.assertFalse(self.run_step()[0], self.run_step()[1])
        self.write_challenge("theorem Pinned.t : False := sorry\n")
        failed, out = self.run_step()
        self.assertTrue(failed)
        self.assertIn(CHALLENGE, out)

    def stub_sl(self, status_output: str, rc: int = 0, tracked: bool = True) -> str:
        sl = self.bin / "sl"
        sl.write_text(
            "#!/usr/bin/env bash\n"
            f'[[ "$1 $2 $3" == "files -- {CHALLENGE}" ]] && exit {0 if tracked else 1}\n'
            f'[[ "$1 $2 $3" == "status -- {CHALLENGE}" ]] || '
            '{ echo "bad args: $*" >&2; exit 9; }\n'
            f"printf '%s' {status_output!r}\n"
            "echo 'watchman warning on stderr' >&2\n"
            f"exit {rc}\n"
        )
        sl.chmod(0o755)
        return f"{self.bin}:{os.environ['PATH']}"

    def test_sapling_stub(self) -> None:
        for marker in (".sl", ".hg"):
            with self.subTest(marker):
                (self.tmp / "repo" / marker).mkdir(exist_ok=True)
                self.assertFalse(self.run_step(self.stub_sl(""))[0])
                failed, out = self.run_step(self.stub_sl(f"M {CHALLENGE}\n"))
                self.assertTrue(failed)
                self.assertIn(f"M {CHALLENGE}", out)
                failed, out = self.run_step(self.stub_sl("", rc=255))
                self.assertTrue(failed)
                self.assertIn("sl status failed", out)
                (self.tmp / "repo" / marker).rmdir()

    def test_git_ignored_challenge(self) -> None:
        """An ignored, never committed challenge shows no plain status: still a failure."""
        self.git("init", "-q")
        (self.tmp / "repo" / ".gitignore").write_text("Challenge.lean\n")
        self.write_challenge()
        failed, out = self.run_step()
        self.assertTrue(failed, out)
        self.assertIn("!! ", out)

    def test_sapling_stub_untracked_challenge(self) -> None:
        (self.tmp / "repo" / ".sl").mkdir()
        self.write_challenge()
        self.assertFalse(self.run_step(self.stub_sl(""))[0])
        failed, out = self.run_step(self.stub_sl("", tracked=False))
        self.assertTrue(failed, out)
        self.assertIn("not tracked", out)

    @unittest.skipUnless(shutil.which("sl"), "no Sapling installed")
    def test_sapling_real_ignored_challenge(self) -> None:
        repo = self.tmp / "repo"
        if subprocess.run(["sl", "init", "--git", str(repo)], capture_output=True).returncode:
            self.skipTest("sl init --git unavailable")
        (repo / ".gitignore").write_text("Challenge.lean\n")
        self.write_challenge()
        failed, out = self.run_step()
        self.assertTrue(failed, out)
        self.assertIn("not tracked", out)

    def test_nearest_checkout_wins(self) -> None:
        """An sl checkout inside a git work tree (or the reverse) answers for itself."""
        self.git("init", "-q")
        (self.proj / ".sl").mkdir()
        failed, out = self.run_step(self.stub_sl(f"M {CHALLENGE}\n"))
        self.assertTrue(failed, out)

    @unittest.skipUnless(shutil.which("sl"), "no Sapling installed")
    def test_sapling_real(self) -> None:
        repo = self.tmp / "repo"
        sl = ["sl", "--config", "ui.username=t <t@example.com>"]
        if subprocess.run([*sl, "init", "--git", str(repo)], capture_output=True).returncode:
            self.skipTest("sl init --git unavailable")
        self.assertFalse(self.run_step()[0], "no challenge yet")
        self.write_challenge()
        self.assertTrue(self.run_step()[0], "an untracked challenge is not the owner's")
        subprocess.run([*sl, "add", CHALLENGE], cwd=self.proj, check=True, capture_output=True)
        subprocess.run(
            [*sl, "commit", "-m", "challenge"], cwd=repo, check=True, capture_output=True
        )
        self.assertFalse(self.run_step()[0], self.run_step()[1])
        self.write_challenge("theorem Pinned.t : False := sorry\n")
        self.assertTrue(self.run_step()[0])

    def test_no_checkout_fails(self) -> None:
        self.write_challenge()
        failed, out = self.run_step()
        if any((p / m).exists() for p in self.proj.parents for m in (".git", ".sl", ".hg")):
            self.skipTest("the temp directory is inside a checkout")
        self.assertTrue(failed)
        self.assertIn("not a git or Sapling (sl) checkout", out)


if __name__ == "__main__":
    unittest.main()
