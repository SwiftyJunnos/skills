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

"""Offline tests for scripts/pin-check.sh: stub lake, lean, bwrap and uname, never a real proof.

Run: python3 skills/code-proof/tests/test_pin_check.py
Covers the non-Linux stop, the built-in `lake comparator` call, heartbeat cleanup, the
timeout and signal diagnostics, and the standalone tools' version refusal.
"""

import os
import shutil
import subprocess
import tempfile
import time
import unittest
from pathlib import Path

SKILL = Path(__file__).resolve().parent.parent
BASH = shutil.which("bash")
assert BASH is not None

LAKE = """#!/bin/sh
echo "$@" >>"$CALLS"
case "$1" in
  help)
    if [ -n "${NO_BUILTIN:-}" ]; then echo "USAGE:"; echo "  lake [OPTIONS] <COMMAND>"
    else echo "USAGE:"; echo "  lake comparator [--config <FILE>]"; fi ;;
  comparator)
    [ -n "${LAKE_STDERR:-}" ] && echo "$LAKE_STDERR" >&2
    [ -n "${LAKE_SLEEP:-}" ] && exec sleep "$LAKE_SLEEP"
    exit "${LAKE_RC:-0}" ;;
  env) shift; exec "$@" ;;
esac
"""

CHALLENGE = """-- proved-in: Demo
-- solution-imports: ProofsLib
namespace Demo
theorem Pinned.sq (a : Nat) : a * a = a ^ 2 := sorry
end Demo
"""


class PinCheck(unittest.TestCase):
    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory(prefix="code-proof-pin-check-test-")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.skill = self.root / "skill"
        for relative in (
            "config.env",
            "scripts/memory-budget.sh",
            "scripts/memguard.sh",
            "scripts/pin-check.sh",
        ):
            dest = self.skill / relative
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(SKILL / relative, dest)
        self.bin = self.root / "bin"
        self.bin.mkdir()
        self.calls = self.root / "calls"
        self.calls.write_text("")
        self.stub("lake", LAKE)
        self.stub("lean", 'echo "Lean (version 4.35.0, x86_64-unknown-linux-gnu, Release)"\n')
        self.stub("bwrap", "exit 0\n")
        self.stub("uname", 'echo "${UNAME:-Linux}"\n')
        self.proj = self.root / "proj"
        (self.proj / "pinned/Pinned").mkdir(parents=True)
        (self.proj / "pinned/Pinned/Challenge.lean").write_text(CHALLENGE)
        self.tools = self.root / "pin-tools"

    def stub(self, name: str, body: str) -> None:
        path = self.bin / name
        path.write_text(body if body.startswith("#!") else "#!/bin/sh\n" + body)
        path.chmod(0o755)

    def run_pin(self, *args: str, **env: str) -> subprocess.CompletedProcess[str]:
        e = {
            "PATH": f"{self.bin}:{os.environ['PATH']}",
            "HOME": os.environ.get("HOME", str(self.root)),  # git may write there after exit
            "TMPDIR": str(self.root),
            "CALLS": str(self.calls),
            "LHL_DIST": "elan",
            "MEMGUARD_HELD": "1",  # memguard execs the job: no slot, no systemd scope
            "PIN_TOOLS_DIR": str(self.tools),
            "LEANSEM_DIR": str(self.root / "semantics"),
        }
        e.update(env)
        return subprocess.run(
            [BASH, str(self.skill / "scripts/pin-check.sh"), *(args or (str(self.proj),))],
            env=e,
            capture_output=True,
            text=True,
            timeout=60,
        )

    def test_non_linux_stops(self) -> None:
        r = self.run_pin(UNAME="Darwin")
        self.assertEqual(r.returncode, 3, r.stdout + r.stderr)
        self.assertIn("needs Linux", r.stdout)
        self.assertNotIn("comparator", self.calls.read_text())

    def test_builtin_lake_comparator(self) -> None:
        r = self.run_pin()
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("built-in lake comparator", r.stdout)
        self.assertIn("comparator --config pinned/comparator.json", self.calls.read_text())
        self.assertNotIn("env", self.calls.read_text().split())  # not under the outer `lake env`
        config = (self.proj / "pinned/comparator.json").read_text()
        self.assertIn('"Demo.Pinned.sq"', config)
        solution = (self.proj / "pinned/Pinned/Solution.lean").read_text()
        self.assertIn("theorem Demo.Pinned.sq : type_of% @Demo.sq := @Demo.sq", solution)

    def test_probe(self) -> None:
        r = self.run_pin("--probe", str(self.proj))
        self.assertEqual((r.returncode, r.stdout.strip()), (0, "builtin"))
        r = self.run_pin("--probe", str(self.proj), NO_BUILTIN="1")
        self.assertEqual(r.returncode, 0)
        self.assertTrue(r.stdout.startswith("standalone "), r.stdout)
        r = self.run_pin("--probe", str(self.proj), UNAME="Darwin")
        self.assertEqual(r.returncode, 1)
        self.assertTrue(r.stdout.startswith("none "), r.stdout)

    def test_missing_bwrap_falls_back_to_standalone_on_elan(self) -> None:
        self.stub("bwrap", "exit 1\n")
        r = self.run_pin("--probe", str(self.proj))
        self.assertIn("standalone", r.stdout)
        self.assertIn("cannot create a sandbox", r.stdout)

    def test_heartbeat_does_not_hold_output(self) -> None:
        # The job ends long before the next beat: the captured output must close with it.
        t0 = time.monotonic()
        r = self.run_pin(PIN_CHECK_HEARTBEAT_S="20", LAKE_SLEEP="1")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertLess(time.monotonic() - t0, 12)

    def test_heartbeat_lines(self) -> None:
        r = self.run_pin(PIN_CHECK_HEARTBEAT_S="1", LAKE_SLEEP="3")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("comparator running", r.stderr)
        self.assertIn("comparator exit 0", r.stdout)

    def test_invalid_limits(self) -> None:
        for env in ({"PIN_CHECK_TIMEOUT_S": "30m"}, {"PIN_CHECK_HEARTBEAT_S": "0"}):
            r = self.run_pin(**env)
            self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
            self.assertIn("must be", r.stdout)

    @unittest.skipUnless(shutil.which("timeout"), "no timeout(1)")
    def test_timeout_leading_zero_is_decimal(self) -> None:
        # 08 is not valid octal: it must still mean 8 seconds, not disable the limit.
        r = self.run_pin(PIN_CHECK_TIMEOUT_S="01", PIN_CHECK_HEARTBEAT_S="08", LAKE_SLEEP="30")
        self.assertEqual(r.returncode, 124, r.stdout + r.stderr)
        self.assertIn("TIMEOUT after 1s", r.stdout)
        real = shutil.which("timeout")
        self.stub("timeout", f'echo "timeout $*" >>"$CALLS"\nexec "{real}" "$@"\n')
        r = self.run_pin(PIN_CHECK_TIMEOUT_S="08")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("timeout --kill-after=30 8 lake comparator", self.calls.read_text())

    @unittest.skipUnless(shutil.which("timeout"), "no timeout(1)")
    def test_timeout(self) -> None:
        r = self.run_pin(PIN_CHECK_TIMEOUT_S="1", LAKE_SLEEP="30")
        self.assertEqual(r.returncode, 124, r.stdout + r.stderr)
        self.assertIn("TIMEOUT after 1s", r.stdout)
        self.assertIn("statement closure", r.stdout)

    def test_child_signal_diagnostic(self) -> None:
        r = self.run_pin(LAKE_STDERR="error: Child exited with 139", LAKE_RC="1")
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        self.assertIn("signal 11", r.stdout)
        self.assertIn("ulimit -s", r.stdout)

    def standalone_tools(self, tag: str) -> None:
        for tool in ("comparator", "lean4export"):
            repo = self.tools / tool
            repo.mkdir(parents=True)
            git = ["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@t"]
            subprocess.run([*git, "init", "-q"], check=True)
            subprocess.run([*git, "commit", "-q", "--allow-empty", "-m", "x"], check=True)
            subprocess.run([*git, "tag", tag], check=True)
        exe = self.tools / "comparator/.lake/build/bin/comparator"
        exe.parent.mkdir(parents=True)
        exe.write_text("#!/bin/sh\necho comparator ran\n")
        exe.chmod(0o755)
        for tool in ("landrun/landrun", "lean4export/.lake/build/bin/lean4export"):
            path = self.tools / tool
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("#!/bin/sh\n")
            path.chmod(0o755)

    def test_standalone_refuses_stale_tags(self) -> None:
        self.standalone_tools("v4.34.0")
        r = self.run_pin(NO_BUILTIN="1")
        self.assertEqual(r.returncode, 3, r.stdout + r.stderr)
        self.assertIn("is at v4.34.0, config.env wants v4.35.0", r.stdout)

    def test_standalone_refuses_other_lean(self) -> None:
        self.standalone_tools("v4.35.0")
        self.stub("lean", 'echo "Lean (version 4.34.0, x86_64-unknown-linux-gnu, Release)"\n')
        r = self.run_pin(NO_BUILTIN="1")
        self.assertEqual(r.returncode, 3, r.stdout + r.stderr)
        self.assertIn("the project's Lean is 4.34.0", r.stdout)

    def test_comparator_bin_still_checks_cached_lean4export(self) -> None:
        self.standalone_tools("v4.34.0")
        external = self.root / "external-comparator"
        external.write_text("#!/bin/sh\necho external ran\n")
        external.chmod(0o755)
        r = self.run_pin(NO_BUILTIN="1", COMPARATOR_BIN=str(external))
        self.assertEqual(r.returncode, 3, r.stdout + r.stderr)
        self.assertIn("lean4export is at v4.34.0, config.env wants v4.35.0", r.stdout)
        self.assertNotIn("external ran", r.stdout)

    def test_comparator_bin_with_matching_lean4export_runs(self) -> None:
        self.standalone_tools("v4.35.0")
        tag = ["git", "-C", str(self.tools / "comparator"), "tag", "-d", "v4.35.0"]
        subprocess.run(tag, check=True, capture_output=True)  # not checked: COMPARATOR_BIN
        external = self.root / "external-comparator"
        external.write_text("#!/bin/sh\necho external ran\n")
        external.chmod(0o755)
        r = self.run_pin(NO_BUILTIN="1", COMPARATOR_BIN=str(external))
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("external ran", r.stdout)

    def test_standalone_runs_matching_tools(self) -> None:
        self.standalone_tools("v4.35.0")
        r = self.run_pin(NO_BUILTIN="1")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("comparator ran", r.stdout)


if __name__ == "__main__":
    unittest.main()
