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

"""Exercise guard startup with a synthetic cgroup tree; no systemd bus, network or Lean."""

import select
import shutil
import signal
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SKILL = Path(__file__).resolve().parents[1]
GUARD = SKILL / "scripts" / "memguard.sh"
PREFLIGHT = SKILL / "scripts" / "preflight.sh"
SYSTEMD_RUN = """#!/bin/sh
set -eu
[ "$1 $2 $3" = '--user --scope --quiet' ]
unit=${4#--unit=}
[ "$5" = -p ]
[ "$7" = -p ]
[ "$9" = -- ]
memory=$6 swap=$8
shift 9
[ "$1" = /bin/sh ]
[ "$3" = "$unit" ]
[ "$4" = /proc/self/cgroup ]
[ "$5" = /sys/fs/cgroup ]
helper=$2 mode=$6 memory_request=$7 swap_request=$8
shift 8
[ "$memory" = "MemoryMax=$memory_request" ]
[ "$swap" = "MemorySwapMax=$swap_request" ]
printf '%s %s %s\\n' "$mode" "$memory" "$swap" >> "$HOME/scopes"
case $BACKEND in
  no-bus) echo 'Failed to connect to user scope bus' >&2; exit 1 ;;
  no-marker) exit 0 ;;
  hung) trap '' TERM; exec sleep 60 ;;
esac
if [ "$mode" = probe ]; then
  [ "$memory_request" = 33554432 ]
  [ "$swap_request" = 0 ]
  [ $# -eq 0 ]
  bytes=33554432 swap_bytes=0
else
  bytes=${ACTUAL_MEMORY-$memory_request} swap_bytes=${ACTUAL_SWAP-$swap_request}
fi
scope=$unit hierarchy='0::'
case $BACKEND:$mode in
  no-memory:probe | lost-memory:run) bytes=max ;;
  weaker-probe:probe) bytes=67108864 ;;
  stricter-probe:probe) bytes=16777216 ;;
  no-swap:probe) swap_bytes=max ;;
  wrong-scope:probe | lost-scope:run) scope=other.scope ;;
  v1:probe) hierarchy='5:memory:' ;;
esac
mkdir -p "$HOME/cgroup/$scope"
printf '%s/%s\\n' "$hierarchy" "$scope" > "$HOME/membership"
case $BACKEND:$mode in
  missing-memory:probe | lost-memory-file:run) ;;
  *) printf '%s\\n' "$bytes" > "$HOME/cgroup/$scope/memory.max" ;;
esac
case $BACKEND:$mode in
  swapless:* | lost-swap:run) ;;
  unreadable-swap:* | lost-readable-swap:run)
    # A directory makes read fail even under root; chmod alone would not.
    mkdir "$HOME/cgroup/$scope/memory.swap.max" ;;
  dangling-swap:* | lost-valid-swap:run)
    ln -s absent "$HOME/cgroup/$scope/memory.swap.max" ;;
  *) printf '%s\\n' "$swap_bytes" > "$HOME/cgroup/$scope/memory.swap.max" ;;
esac
exec /bin/sh "$helper" "$unit" "$HOME/membership" "$HOME/cgroup" "$mode" \\
  "$memory_request" "$swap_request" "$@"
"""


class MemguardTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.bin = self.root / "bin"
        self.bin.mkdir()
        # Whitelist utilities; dropping a stub cannot accidentally find a host backend or Lean.
        tools = (
            "awk basename bash cat cut date df dirname grep head ln mkdir nproc flock perl "
            "pagesize sed seq sleep sysctl timeout tr uname vm_stat wc"
        )
        for tool in tools.split():
            if target := shutil.which(tool):
                (self.bin / tool).symlink_to(target)
        semantics = self.root / "semantics"
        semantics.mkdir()
        (semantics / "lakefile.toml").touch()
        toolchain = (SKILL / "breeze" / "lean" / "lean-toolchain").read_text()
        (semantics / "lean-toolchain").write_text(toolchain)
        self.env = {
            "PATH": str(self.bin),
            "HOME": str(self.root),
            "LC_ALL": "C",
            "LHL_DIST": "elan",
            "LEANSEM_DIR": str(semantics),
            "MEMGUARD_SLOTS": "1",
            "MEMGUARD_THREADS": "2",
            "MEMGUARD_MAX": "1G",
            "MEMGUARD_MIN_AVAILABLE_GB": "0",
            "MEMGUARD_LOCK_DIR": str(self.root / "locks"),
            "BACKEND": "usable",
        }
        self.scopes = self.root / "scopes"
        self.stub("systemd-run", SYSTEMD_RUN)
        self.stub("git", "#!/bin/sh\nexit 1\n")  # No git/network, including ls-remote.
        self.stub("lean", '#!/bin/sh\nprintf "Lean fixture %s\\n" ' + toolchain.strip() + "\n")
        for tool in ("elan", "lake"):
            self.stub(tool, "#!/bin/sh\nexit 0\n")
        self.target = self.root / "target.c"
        self.target.touch()

    def stub(self, name: str, content: str) -> None:
        path = self.bin / name
        path.unlink(missing_ok=True)  # Replace whitelist links, never write through to host tools.
        path.write_text(content)
        path.chmod(0o755)

    def invoke(self, *args: str | Path, stdin: str = "") -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            args, env=self.env, input=stdin, capture_output=True, text=True, timeout=12
        )

    def denied(self, reason: str) -> None:
        mark = self.root / "payload-started"
        result = self.invoke(GUARD, "/bin/sh", "-c", ': >"$1"', "sh", mark)
        self.assertEqual(result.returncode, 75, result)
        self.assertIn("STOP", result.stderr)
        self.assertIn(reason, result.stderr)
        self.assertFalse(mark.exists())

    def test_no_bus_stops_both_callers(self) -> None:
        self.env["BACKEND"] = "no-bus"
        result = self.invoke(PREFLIGHT, "--lane", "flight", self.target)
        self.assertEqual(result.returncode, 3, result)
        self.assertIn("STOP  memory guard: systemd user scope unavailable", result.stdout)
        self.assertIn("working systemd user session", result.stdout)
        self.assertNotIn("verified capped systemd user scope", result.stdout)
        self.denied("Failed to connect to user scope bus")
        self.assertEqual(
            self.scopes.read_text().splitlines(), ["probe MemoryMax=33554432 MemorySwapMax=0"] * 2
        )
        self.assertFalse((self.root / "locks").exists())

    def test_missing_systemd_run_never_falls_back(self) -> None:
        (self.bin / "systemd-run").unlink()
        self.denied("systemd-run not found")

    def test_missing_timeout_never_runs_unbounded_probe(self) -> None:
        (self.bin / "timeout").unlink(missing_ok=True)
        self.denied("timeout not found")
        self.assertFalse(self.scopes.exists())

    def test_zero_without_marker_is_not_success(self) -> None:
        self.env["BACKEND"] = "no-marker"
        self.denied("without the verified cap marker")

    def test_hung_backend_times_out_even_if_it_ignores_term(self) -> None:
        self.env["BACKEND"] = "hung"
        self.denied("timed out")

    def test_scope_must_have_own_memory_and_swap_caps(self) -> None:
        for backend in ("missing-memory", "no-memory", "no-swap", "wrong-scope", "v1"):
            with self.subTest(backend=backend):
                self.env["BACKEND"] = backend
                self.denied("no verified memory cap in the new systemd user scope")

    def test_cap_lost_after_probe_blocks_payload(self) -> None:
        self.env["BACKEND"] = "lost-memory"
        self.denied("no verified memory cap in the new systemd user scope")
        self.assertIn("run MemoryMax=1073741824 MemorySwapMax=0", self.scopes.read_text())

    def test_weaker_finite_memory_is_rejected(self) -> None:
        self.env["ACTUAL_MEMORY"] = str(1 << 40)
        self.denied("required memory <= 1073741824 bytes")
        self.assertIn("run MemoryMax=1073741824 MemorySwapMax=0", self.scopes.read_text())

    def test_weaker_finite_nonzero_swap_is_rejected(self) -> None:
        self.env["MEMGUARD_SWAP_MAX"] = "1G"
        self.env["ACTUAL_SWAP"] = str(1 << 40)
        self.denied("swap <= 1073741824 bytes")
        self.assertIn("run MemoryMax=1073741824 MemorySwapMax=1073741824", self.scopes.read_text())

    def test_zero_swap_rejects_any_positive_actual_limit(self) -> None:
        self.env["ACTUAL_SWAP"] = "4096"
        self.denied("swap <= 0 bytes")

    def test_matching_and_stricter_caps_accept_payload(self) -> None:
        self.env["MEMGUARD_MAX"] = "1024M"
        self.env["MEMGUARD_SWAP_MAX"] = "1048576"
        for memory, swap in ((1 << 30, 1 << 20), (1 << 29, 1 << 19)):
            with self.subTest(memory=memory, swap=swap):
                self.env.update(ACTUAL_MEMORY=str(memory), ACTUAL_SWAP=str(swap))
                result = self.invoke(GUARD, "/bin/sh", "-c", "printf 'payload ran'")
                self.assertEqual(result.returncode, 0, result)
                self.assertEqual(result.stdout, "payload ran")
        self.assertEqual(
            self.scopes.read_text().splitlines()[1::2],
            ["run MemoryMax=1073741824 MemorySwapMax=1048576"] * 2,
        )

    def test_unverifiable_requested_caps_stop_before_scope_creation(self) -> None:
        for value in ("infinity", "50%", "0", "9223372036854775808", "8E", "1P", "01024M"):
            with self.subTest(memory=value):
                self.env["MEMGUARD_MAX"] = value
                self.denied("invalid memory budget")
        self.env.update(MEMGUARD_MAX="1G", MEMGUARD_SWAP_MAX="infinity")
        self.denied("invalid memory budget")
        self.assertFalse(self.scopes.exists())

    def test_lowercase_and_byte_sizes_reach_systemd_as_bytes(self) -> None:
        for memory, swap, memory_bytes, swap_bytes in (
            ("1024k", "1m", 1 << 20, 1 << 20),
            ("1024m", "1g", 1 << 30, 1 << 30),
            ("1073741824", "0g", 1 << 30, 0),
        ):
            with self.subTest(memory=memory, swap=swap):
                self.env.update(MEMGUARD_MAX=memory, MEMGUARD_SWAP_MAX=swap)
                result = self.invoke(GUARD, "/bin/sh", "-c", "printf 'payload ran'")
                self.assertEqual(result.returncode, 0, result)
                self.assertEqual(result.stdout, "payload ran")
                self.assertEqual(
                    self.scopes.read_text().splitlines()[-1],
                    f"run MemoryMax={memory_bytes} MemorySwapMax={swap_bytes}",
                )

    def test_per_command_sizes_use_the_shared_grammar(self) -> None:
        for value in ("01024M", "01", "1P", "1p", "1E", "1e", "0", "50%"):
            with self.subTest(cap=value):
                mark = self.root / "payload-started"
                result = self.invoke(GUARD, "-m", value, "/bin/sh", "-c", ': >"$1"', "sh", mark)
                self.assertEqual(result.returncode, 75, result)
                self.assertIn("STOP cap", result.stderr)
                self.assertFalse(mark.exists())
                self.assertFalse(self.scopes.exists())
        result = self.invoke(GUARD, "-m", "512m", "/bin/sh", "-c", "printf 'payload ran'")
        self.assertEqual(result.returncode, 0, result)
        self.assertEqual(result.stdout, "payload ran")
        self.assertIn("run MemoryMax=536870912 MemorySwapMax=0", self.scopes.read_text())

    def test_invalid_swap_sizes_stop_before_scope_creation(self) -> None:
        for value in ("00", "01M", "1P", "1p", "1E", "1e", "-1", "max"):
            with self.subTest(swap=value):
                self.env["MEMGUARD_SWAP_MAX"] = value
                self.denied("MEMGUARD_SWAP_MAX")
                self.assertFalse(self.scopes.exists())
                self.assertFalse((self.root / "locks").exists())

    def test_swapless_kernel_accepts_only_zero_swap_bound(self) -> None:
        self.env["BACKEND"] = "swapless"
        probe = self.invoke(GUARD, "--probe")
        self.assertEqual(probe.returncode, 0, probe)
        result = self.invoke(PREFLIGHT, "--lane", "flight", self.target)
        self.assertEqual(result.returncode, 0, result)
        self.assertIn("OK    memory guard: verified capped systemd user scope", result.stdout)
        result = self.invoke(GUARD, "/bin/sh", "-c", "printf 'payload ran'")
        self.assertEqual(result.returncode, 0, result)
        self.assertEqual(result.stdout, "payload ran")
        self.env["MEMGUARD_SWAP_MAX"] = "1M"
        self.denied("swap <= 1048576 bytes")

    def test_swap_control_absent_after_probe_requires_zero_bound(self) -> None:
        self.env["BACKEND"] = "lost-swap"
        result = self.invoke(GUARD, "/bin/sh", "-c", "printf 'payload ran'")
        self.assertEqual(result.returncode, 0, result)
        self.assertEqual(result.stdout, "payload ran")
        self.env["MEMGUARD_SWAP_MAX"] = "1M"
        self.denied("swap <= 1048576 bytes")

    def test_existing_unreadable_swap_is_not_treated_as_absent(self) -> None:
        for backend in (
            "unreadable-swap",
            "dangling-swap",
            "lost-readable-swap",
            "lost-valid-swap",
        ):
            with self.subTest(backend=backend):
                self.env["BACKEND"] = backend
                self.denied("no verified memory cap in the new systemd user scope")

    def test_memory_control_and_scope_identity_cannot_be_lost_after_probe(self) -> None:
        for backend in ("lost-memory-file", "lost-scope"):
            with self.subTest(backend=backend):
                self.env["BACKEND"] = backend
                self.denied("no verified memory cap in the new systemd user scope")

    def test_malformed_actual_limits_fail_closed(self) -> None:
        for field in ("ACTUAL_MEMORY", "ACTUAL_SWAP"):
            for value in ("max", "bad", "-1", "", "999999999999999999999999"):
                with self.subTest(field=field, value=value):
                    self.env[field] = value
                    self.denied("no verified memory cap in the new systemd user scope")
            self.env.pop(field)
        self.env["ACTUAL_MEMORY"] = "0"
        self.denied("no verified memory cap in the new systemd user scope")

    def test_invalid_budget_rejects_probe_before_any_scope(self) -> None:
        self.env["MEMGUARD_SLOTS"] = "0"
        result = self.invoke(GUARD, "--probe")
        self.assertEqual(result.returncode, 75, result)
        self.assertIn("invalid memory budget", result.stderr)
        self.assertFalse(self.scopes.exists())
        self.assertFalse((self.root / "locks").exists())

    def test_rebased_static_partition_applies_to_per_command_cap(self) -> None:
        # SourceMetadataMemoryBudget controls only: synthetic scope/marker, no real C job.
        self.env.update(MEMGUARD_SLOTS="3", MEMGUARD_RESERVE_GB="0")
        budget = self.invoke(
            "bash",
            "-c",
            'source "$1"; printf "%s" "$MEMGUARD_BUDGET_BYTES"',
            "sh",
            SKILL / "config.env",
        )
        self.assertEqual(budget.returncode, 0, budget)
        allowance = int(budget.stdout) // 3
        mark = self.root / "payload-started"
        result = self.invoke(
            GUARD, "-m", str(allowance + 1), "/bin/sh", "-c", ': >"$1"', "sh", mark
        )
        self.assertEqual(result.returncode, 75, result)
        self.assertIn("exceeds effective RAM minus reserve", result.stderr)
        self.assertFalse(mark.exists())
        self.assertFalse(self.scopes.exists())
        self.assertFalse((self.root / "locks").exists())
        result = self.invoke(GUARD, "-m", str(allowance), "/bin/sh", "-c", "printf 'payload ran'")
        self.assertEqual(result.returncode, 0, result)
        self.assertEqual(result.stdout, "payload ran")
        self.assertIn(f"run MemoryMax={allowance} MemorySwapMax=0", self.scopes.read_text())

    def test_shared_size_parser_suffixes_and_overflow(self) -> None:
        for value, expected in (
            ("1K", 1 << 10),
            ("1k", 1 << 10),
            ("1M", 1 << 20),
            ("1m", 1 << 20),
            ("1G", 1 << 30),
            ("1g", 1 << 30),
            ("1T", 1 << 40),
            ("1t", 1 << 40),
            ("0", 0),
            ("1048576", 1 << 20),
        ):
            with self.subTest(value=value):
                result = self.invoke(
                    "bash",
                    "-c",
                    'source "$1"; memguard_size_bytes "$2"',
                    "sh",
                    SKILL / "scripts" / "memory-budget.sh",
                    value,
                )
                self.assertEqual(result.returncode, 0, result)
                self.assertEqual(result.stdout, f"{expected}\n")
        for value in ("00", "01K", "1P", "1E", "8388608T", "999999999999999999G"):
            with self.subTest(value=value):
                result = self.invoke(
                    "bash",
                    "-c",
                    'source "$1"; memguard_size_bytes "$2"',
                    "sh",
                    SKILL / "scripts" / "memory-budget.sh",
                    value,
                )
                self.assertEqual(result.returncode, 1, result)
                self.assertEqual(result.stdout, "")

    def test_probe_requires_exact_tiny_memory_limit(self) -> None:
        for backend in ("weaker-probe", "stricter-probe"):
            with self.subTest(backend=backend):
                self.env["BACKEND"] = backend
                self.denied("no verified memory cap in the new systemd user scope")
                self.assertFalse((self.root / "locks").exists())

    def test_rebased_available_memory_gate_still_blocks_payload(self) -> None:
        awk = shutil.which("awk")
        assert awk is not None
        (self.bin / "awk").unlink()  # Replace the whitelist link, never its host target.
        self.stub(
            "awk",
            '#!/bin/sh\ncase "$1" in *MemAvailable*) printf "0\\n" ;;\n'
            f'*) exec "{awk}" "$@" ;; esac\n',
        )
        # Exercise both host-memory branches deterministically. macOS reads vm_stat;
        # Linux reads /proc/meminfo. Neither fixture starts a workload.
        self.stub(
            "vm_stat",
            '#!/bin/sh\nprintf "Pages free: 0.\\nPages inactive: 0.\\nPages speculative: 0.\\n"\n',
        )
        self.stub("pagesize", '#!/bin/sh\nprintf "4096\\n"\n')
        self.env["MEMGUARD_MIN_AVAILABLE_GB"] = "1"
        mark = self.root / "payload-started"
        result = self.invoke(GUARD, "/bin/sh", "-c", ': >"$1"', "sh", mark)
        self.assertEqual(result.returncode, 75, result)
        self.assertIn("refusing to start, 0 GB available < 1 GB", result.stderr)
        self.assertFalse(mark.exists())
        self.assertEqual(
            self.scopes.read_text().splitlines(), ["probe MemoryMax=33554432 MemorySwapMax=0"]
        )

    def test_preflight_and_probe_accept_verified_scope(self) -> None:
        probe = self.invoke(GUARD, "--probe")
        self.assertEqual(probe.returncode, 0, probe)
        self.assertFalse((self.root / "locks").exists())
        result = self.invoke(PREFLIGHT, "--lane", "flight", self.target)
        self.assertEqual(result.returncode, 0, result)
        self.assertIn("OK    memory guard: verified capped systemd user scope", result.stdout)

    def test_nested_payload_preserves_slot_threads_stdin_args_and_status(self) -> None:
        result = self.invoke(
            GUARD,
            "-m",
            "2G",
            GUARD,
            "/bin/sh",
            "-c",
            'IFS= read -r line; printf "%s/%s/%s/%s\\n" "$MEMGUARD_HELD" '
            '"$LEAN_NUM_THREADS" "$line" "$1"; exit 42',
            "sh",
            "quoted arg",
            stdin="from stdin\n",
        )
        self.assertEqual(result.returncode, 42, result)
        self.assertEqual(result.stdout, "1/2/from stdin/quoted arg\n")
        self.assertIn("slot 1/1", result.stderr)
        self.assertEqual(
            self.scopes.read_text().splitlines(),
            [
                "probe MemoryMax=33554432 MemorySwapMax=0",
                "run MemoryMax=2147483648 MemorySwapMax=0",
            ],
        )

    def test_sigkill_diagnostic_and_status(self) -> None:
        result = self.invoke(GUARD, "/bin/sh", "-c", 'kill -KILL "$$"')
        self.assertEqual(result.returncode, 137, result)
        self.assertIn("memguard: KILLED (SIGKILL)", result.stderr)

    def test_term_is_forwarded(self) -> None:
        with subprocess.Popen(
            [
                GUARD,
                sys.executable,
                "-c",
                "import signal; print('ready', flush=True); signal.pause()",
            ],
            env=self.env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        ) as proc:
            try:
                assert proc.stdout is not None
                self.assertTrue(select.select([proc.stdout], [], [], 8)[0])
                self.assertEqual(proc.stdout.readline(), "ready\n")
                proc.send_signal(signal.SIGTERM)
                _, err = proc.communicate(timeout=8)
                self.assertEqual(proc.returncode, 143, err)
                self.assertIn("memguard: TERMINATED (SIGTERM)", err)
            finally:
                if proc.poll() is None:
                    proc.send_signal(signal.SIGTERM)
                    proc.communicate(timeout=8)


if __name__ == "__main__":
    unittest.main()
