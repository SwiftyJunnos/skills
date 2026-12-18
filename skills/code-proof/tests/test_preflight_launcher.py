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

"""Offline launcher/preflight regressions: stub python3 and Lean, never network or proofs.

Run: python3 skills/code-proof/tests/test_preflight_launcher.py
The python3 stub runs the checker with this test's Python and logs each call; it models
the supported launcher contract (python3 3.11+, no uv) including a too-old interpreter.
"""

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SKILL = Path(__file__).resolve().parent.parent
BASH = shutil.which("bash")
assert BASH is not None


class LauncherPreflight(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory(prefix="code-proof-launcher-test-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.skill = self.root / "skill with spaces"
        self.bin = self.root / "bin"
        self.bin.mkdir()
        self.calls = self.root / "calls"
        self.calls.write_text("")
        for relative in (
            "config.env",
            "scripts/memory-budget.sh",
            "scripts/preflight.sh",
            "breeze/bin/breeze_check.py",
            "breeze/bin/breeze-freeze",
            "breeze/bin/BreezeAudit.lean",
            "breeze/lean/lean-toolchain",
        ):
            source = SKILL / relative
            dest = self.skill / relative
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, dest)
        # This suite isolates launcher ordering, not systemd delegation. Flight probes
        # the backend on a separate path; its actual scope is covered by test_memguard.
        guard = self.skill / "scripts/memguard.sh"
        guard.write_text(
            f"#!{BASH}\n"
            "[[ $# -eq 1 && $1 == --probe ]] || exit 99\n"
            'printf "guard probe\\n" >>"$CALLS"\n'
            'printf "fixture capped scope\\n"\n'
        )
        guard.chmod(0o755)
        self.semantics = self.root / "semantics"
        self.semantics.mkdir()
        self.toolchain = (self.skill / "breeze/lean/lean-toolchain").read_text()
        (self.semantics / "lean-toolchain").write_text(self.toolchain)
        # An allowlist PATH prevents the host's Python, Lean or network clients leaking in.
        for tool in (
            "bash",
            "env",
            "dirname",
            "awk",
            "cat",
            "tail",
            "sed",
            "head",
            "cut",
            "grep",
            "find",
            "wc",
            "tr",
            "df",
        ):
            executable = shutil.which(tool)
            assert executable is not None, tool
            (self.bin / tool).symlink_to(executable)
        # Mirror config.env: nproc is optional; macOS uses sysctl for CPUs and RAM.
        for tool in ("nproc", "sysctl"):
            if executable := shutil.which(tool):
                (self.bin / tool).symlink_to(executable)
        self.env = {
            "PATH": str(self.bin),
            "HOME": str(self.root / "home"),
            "LHL_DIST": "elan",
            "LEANSEM_DIR": str(self.semantics),
            "CALLS": str(self.calls),
            "PY_MODE": "ready",
            "LAKE_FAIL": "0",
        }
        self.stub("elan", 'printf "elan %s\\n" "$*" >>"$CALLS"\nexit 0\n')
        self.stub(
            "lean",
            'printf "lean %s\\n" "$*" >>"$CALLS"\nprintf \'%s\\n\' \'Lean (version 4.35.0)\'\n',
        )
        self.stub(
            "lake",
            'printf "lake %s\\n" "$*" >>"$CALLS"\nexit "$LAKE_FAIL"\n',
        )
        # Log local revision inspection; no Git or timeout stub starts a child or uses the network.
        self.stub("git", 'printf "git %s\\n" "$*" >>"$CALLS"\nexit 1\n')
        self.stub("timeout", 'printf "timeout %s\\n" "$*" >>"$CALLS"\nexit 1\n')
        for tool in (
            "curl",
            "wget",
            "pip",
            "pip3",
            "python3",
            "gcc",
            "rustc",
            "cargo",
            "go",
            "gh",
            "systemd-run",
        ):
            self.stub(tool, f'printf "FORBIDDEN {tool} %s\\n" "$*" >>"$CALLS"\nexit 99\n')
        self.checker = self.skill / "breeze/bin/breeze_check.py"
        self.preflight = self.skill / "scripts/preflight.sh"

    def stub(self, name: str, body: str) -> None:
        path = self.bin / name
        path.write_text(f"#!{BASH}\n{body}")
        path.chmod(0o755)

    def py(self) -> None:
        path = self.bin / "python3"
        path.write_text(
            f"#!{sys.executable}\n"
            "import os, subprocess, sys\n"
            "args = sys.argv[1:]\n"
            "with open(os.environ['CALLS'], 'a') as f:\n"
            "    f.write('python3 ' + repr(args) + '\\n')\n"
            "mode = os.environ['PY_MODE']\n"
            "if mode == 'broken':\n"
            "    print('python3 unusable', file=sys.stderr)\n"
            "    sys.exit(126)\n"
            "if args[0] == '-c':\n"
            "    # The version gate: a 3.10 interpreter fails it but could still run --help.\n"
            "    sys.exit(1 if mode == '3.10' else 0)\n"
            "assert args[0].endswith('breeze_check.py'), args\n"
            "sys.exit(subprocess.call([sys.executable, *args]))\n"
        )
        path.chmod(0o755)

    def run_command(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            args,
            cwd=self.root,
            env=self.env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=15,
            check=False,
        )

    def run_preflight(self, *args: str) -> subprocess.CompletedProcess[str]:
        return self.run_command(BASH, str(self.preflight), *args)

    def breeze_entries(self) -> tuple[tuple[str, ...], ...]:
        return ((), ("--lane", "breeze", "--semantics", "wp,sc"))

    def non_breeze_entries(self) -> tuple[tuple[str, str], ...]:
        # Inert fixtures; mock Cert's supported platform independently of the test host.
        self.stub("uname", 'case "$1" in -s) echo Linux ;; -m) echo x86_64 ;; *) exit 1 ;; esac\n')
        (self.semantics / "lakefile.toml").write_text('name = "Fixture"\n')
        source = self.root / "fixture.c"
        source.write_text("int fixture(void) { return 0; }\n")
        pc = self.root / "proofcert"
        verifier = pc / "verifier"
        verifier.mkdir(parents=True)
        (verifier / "lakefile.toml").write_text('name = "Fixture"\n')
        (verifier / "lean-toolchain").write_text(self.toolchain)
        self.env["PROOFCERT_DIR"] = str(pc)
        return (("flight", str(source)), ("cert", str(source)))

    def assert_stopped_before_children(self, result: subprocess.CompletedProcess[str]) -> None:
        self.assertEqual(result.returncode, 3, result.stdout)
        self.assertIn("STOP  breeze checker launcher:", result.stdout)
        self.assertIn("PREFLIGHT: 1 STOP(s). Report them to the human and wait.", result.stdout)
        self.assertNotIn("COMMON OK", result.stdout)
        self.assertNotIn("PREFLIGHT OK", result.stdout)
        self.assertNotIn("OK    elan:", result.stdout)
        self.assertNotIn("OK    toolchain:", result.stdout)
        calls = self.calls.read_text().splitlines()
        # Only the failing python3 probe is allowed, never a later Lean/compiler/network child.
        self.assertLessEqual(len(calls), 1, calls)
        for call in calls:
            self.assertTrue(call.startswith("python3 "), calls)
            self.assertTrue("--help" in call or "'-c'" in call, calls)

    def test_no_python3_common_and_breeze_stop_before_children(self) -> None:
        (self.bin / "python3").unlink()
        for args in self.breeze_entries():
            with self.subTest(args=args):
                self.calls.write_text("")
                result = self.run_preflight(*args)
                self.assert_stopped_before_children(result)
                self.assertIn("python3 missing (not on PATH)", result.stdout)
                self.assertIn("3.11 or newer", result.stdout)
                self.assertIn("--help", result.stdout)

    def test_broken_python3_common_and_breeze_stop_before_children(self) -> None:
        self.py()
        self.env["PY_MODE"] = "broken"
        for args in self.breeze_entries():
            with self.subTest(args=args):
                self.calls.write_text("")
                result = self.run_preflight(*args)
                self.assert_stopped_before_children(result)
                self.assertIn("python3 unusable", result.stdout)

    def test_old_python3_common_and_breeze_stop_without_downloads(self) -> None:
        self.py()
        self.env["PY_MODE"] = "3.10"
        for args in self.breeze_entries():
            with self.subTest(args=args):
                self.calls.write_text("")
                result = self.run_preflight(*args)
                self.assert_stopped_before_children(result)
                self.assertIn("python3 is older than 3.11", result.stdout)
                # Version gate rejected it; --help (which a 3.10 stub would pass) never ran.
                self.assertNotIn("--help", self.calls.read_text())

    def test_python_312_and_314_without_uv_pass_launcher(self) -> None:
        # Agentcloud: Python 3.12/3.14, no uv anywhere on PATH.
        self.py()
        self.assertFalse((self.bin / "uv").exists())
        for args in self.breeze_entries():
            with self.subTest(args=args):
                result = self.run_preflight(*args)
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertIn("OK    breeze checker launcher: python3 usable", result.stdout)

    def test_usable_launcher_common_and_breeze_builds_after_help(self) -> None:
        self.py()
        for args, builds in (
            ((), ["lake build"]),
            (
                ("--lane", "breeze", "--semantics", "wp,sc"),
                ["lake build", "lake build BreezeSc"],
            ),
        ):
            with self.subTest(args=args):
                self.calls.write_text("")
                result = self.run_preflight(*args)
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertIn("OK    breeze checker launcher:", result.stdout)
                calls = self.calls.read_text().splitlines()
                self.assertTrue(calls[0].startswith("python3 "), calls)
                self.assertIn("'-c'", calls[0])
                self.assertIn("--help", calls[1])
                self.assertEqual(calls[2:], builds)

    def test_flight_and_cert_skip_launcher_with_missing_or_old_python(self) -> None:
        entries = self.non_breeze_entries()
        # The explicit --lane wins over a conflicting environment default.
        self.env["CODE_PROOF_LANE"] = "breeze"
        for py_installed in (False, True):
            if py_installed:
                self.py()
                self.env["PY_MODE"] = "3.10"
            for lane, source in entries:
                with self.subTest(lane=lane, py_installed=py_installed):
                    self.calls.write_text("")
                    result = self.run_preflight("--lane", lane, source)
                    calls = self.calls.read_text().splitlines()
                    self.assertEqual(result.returncode, 0, result.stdout)
                    self.assertNotIn("breeze checker launcher:", result.stdout)
                    self.assertFalse(
                        any(call.startswith(("python3 ", "FORBIDDEN python3 ")) for call in calls),
                        calls,
                    )
                    self.assertIn("lake build", calls)
                    if lane == "flight":
                        self.assertIn("lean --version", calls)
                        self.assertIn("WARN  C: missing", result.stdout)
                        self.assertIn("WARN  network:", result.stdout)
                        self.assertFalse(
                            any(call.startswith("git ls-remote ") for call in calls), calls
                        )
                    else:
                        self.assertIn("OK    toolchain: proofcert matches", result.stdout)
                        self.assertIn("OK    target: 1 C source/header file(s)", result.stdout)

    def test_cert_honors_source_exclude_dirs(self) -> None:
        _, (_, source) = self.non_breeze_entries()
        for d in ("node_modules", "_build"):
            (self.root / "tree" / d).mkdir(parents=True)
        tree = self.root / "tree"
        (tree / "a.c").write_text("int a(void) { return 0; }\n")
        (tree / "node_modules" / "vendored.py").write_text("x = 1\n")
        (tree / "_build" / "gen.rs").write_text("fn main() {}\n")
        result = self.run_preflight("--lane", "cert", str(tree))
        self.assertNotIn("the cert lane is C only", result.stdout)
        self.assertIn("OK    target: 1 C source/header file(s)", result.stdout)
        self.assertTrue(source)

    def test_cert_lane_runs_disk_check_on_workdir_and_tmp(self) -> None:
        _, (_, source) = self.non_breeze_entries()
        self.env["DISK_MIN_FREE_GB"] = "999999999"
        scratch = self.root / "scratch"
        scratch.mkdir()
        self.env["TMPDIR"] = str(scratch)
        result = self.run_preflight("--lane", "cert", source)
        self.assertIn("WARN  disk:", result.stdout)
        self.assertIn(f"in {scratch}", result.stdout)
        self.assertIn(f"in {self.root}", result.stdout)  # the working directory

    def test_usage_and_fork_reference(self) -> None:
        text = self.preflight.read_text()
        self.assertIn(
            "usage: preflight.sh [--lane breeze|flight|cert] [PATH...]   (--lane needs", text
        )
        self.assertNotIn("The fork", text)

    def test_flight_and_cert_preserve_lean_stops_without_launcher(self) -> None:
        (self.bin / "lean").unlink()
        (self.semantics / "lean-toolchain").write_text("leanprover/lean4:v0.0.0\n")
        for lane, source in self.non_breeze_entries():
            with self.subTest(lane=lane):
                self.calls.write_text("")
                result = self.run_preflight("--lane", lane, source)
                self.assertEqual(result.returncode, 3, result.stdout)
                self.assertNotIn("breeze checker launcher:", result.stdout)
                self.assertIn("STOP  lean missing", result.stdout)
                self.assertIn("STOP  toolchain mismatch:", result.stdout)
                self.assertNotIn("lake ", self.calls.read_text())

    def test_sysctl_cpu_fallback_without_nproc(self) -> None:
        (self.bin / "nproc").unlink(missing_ok=True)
        (self.bin / "sysctl").unlink(missing_ok=True)
        self.stub(
            "sysctl",
            "[[ $1 == -n ]] || exit 1\n"
            'case "$2" in hw.ncpu) echo 7 ;; hw.memsize) echo 8589934592 ;; *) exit 1 ;; esac\n',
        )
        result = self.run_command(
            BASH,
            "-uc",
            'source "$1"; printf "%s\\n" "$MACHINE_CPUS"',
            "bash",
            str(self.skill / "config.env"),
        )
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual(result.stdout, "7\n")

    def test_env_selected_breeze_requires_launcher(self) -> None:
        (self.bin / "python3").unlink()
        self.env["CODE_PROOF_LANE"] = "breeze"
        self.assert_stopped_before_children(self.run_preflight())

    def test_pre_rename_lane_variable_still_selects(self) -> None:
        # ANTONY_LANE, the name before the rename, still picks the lane: flight skips the
        # launcher probe that the no-lane path (python3 old or missing here) would STOP on.
        source = dict(self.non_breeze_entries())["flight"]
        self.env["ANTONY_LANE"] = "flight"
        result = self.run_preflight(source)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("breeze checker launcher:", result.stdout)
        self.assertIn("WARN  C: missing", result.stdout)

    def test_help_describes_same_policy_and_runs_no_lean(self) -> None:
        self.py()
        result = self.run_command(str(self.checker), "--help")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("Supported launcher:", result.stdout)
        self.assertIn("python3 (3.11 or newer)", result.stdout)
        self.assertNotIn("uv", result.stdout)
        self.assertIn("scripts/preflight.sh", result.stdout)
        self.assertNotIn("lake ", self.calls.read_text())

    def test_freeze_uses_python3_and_same_hash_and_hash(self) -> None:
        self.py()
        candidate = self.root / "Verify.lean"
        candidate.write_text(
            "namespace Sample\n/-! ## Encoding -/\ndef prog := 1\n"
            "/-! ## Specification -/\ndef spec := True\n/-! ## Proof -/\nend Sample\n"
        )
        direct = self.run_command(str(self.checker), "--freeze", str(candidate))
        wrapped = self.run_command(str(self.skill / "breeze/bin/breeze-freeze"), str(candidate))
        self.assertEqual(direct.returncode, 0, direct.stdout)
        self.assertEqual(wrapped.returncode, 0, wrapped.stdout)
        self.assertEqual(direct.stdout, wrapped.stdout)
        self.assertRegex(direct.stdout, r"^[0-9a-f]{64}\n$")
        self.assertEqual(self.calls.read_text().count("python3 "), 2)
        self.assertNotIn("lake ", self.calls.read_text())
        self.assertNotIn("FORBIDDEN", self.calls.read_text())

    def test_missing_lean_is_still_a_stop(self) -> None:
        self.py()
        (self.bin / "lean").unlink()
        result = self.run_preflight()
        self.assertEqual(result.returncode, 3, result.stdout)
        self.assertIn("STOP  lean missing", result.stdout)
        self.assertNotIn("lake ", self.calls.read_text())

    def test_toolchain_mismatch_is_still_a_stop(self) -> None:
        self.py()
        (self.semantics / "lean-toolchain").write_text("leanprover/lean4:v0.0.0\n")
        result = self.run_preflight()
        self.assertEqual(result.returncode, 3, result.stdout)
        self.assertIn("STOP  toolchain mismatch", result.stdout)
        self.assertNotIn("lake ", self.calls.read_text())

    def test_lean_build_failure_is_still_a_stop(self) -> None:
        self.py()
        self.env["LAKE_FAIL"] = "1"
        result = self.run_preflight()
        self.assertEqual(result.returncode, 3, result.stdout)
        self.assertIn("STOP  lake build failed", result.stdout)

    def test_bad_usage_never_runs_launcher_or_lean(self) -> None:
        self.py()
        result = self.run_preflight("--lane", "invalid")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertEqual(self.calls.read_text(), "")

    def test_rc11_semantics_is_bad_usage(self) -> None:
        self.py()
        for semantics in ("rc11", "wp,sc,rc11"):
            with self.subTest(semantics=semantics):
                self.calls.write_text("")
                result = self.run_preflight("--lane", "breeze", "--semantics", semantics)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn("rc11 is no longer supported", result.stdout)
                self.assertEqual(self.calls.read_text(), "")


if __name__ == "__main__":
    unittest.main()
