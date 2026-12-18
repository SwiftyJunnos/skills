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

"""UX003 calculation-only budget and fail-before-child regressions; no Lean or network."""

import os
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
GIB = 1 << 30


def environment(**overrides: str) -> dict[str, str]:
    env = {
        key: value
        for key, value in os.environ.items()
        if not key.startswith("MEMGUARD_") and key != "LEAN_NUM_THREADS"
    }
    env.update(overrides)
    return env


def shell(
    code: str, *, stdin: str = "", overrides: dict[str, str] | None = None
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["bash", "-c", 'source "$1"; ' + code, "test", str(SCRIPTS / "memory-budget.sh")],
        input=stdin,
        capture_output=True,
        text=True,
        env=environment(**(overrides or {})),
        timeout=10,
        check=False,
    )


def defaults(
    gib: int, *, cpus: int = 48, overrides: dict[str, str] | None = None
) -> subprocess.CompletedProcess[str]:
    return shell(
        f"if memguard_budget_defaults {gib * GIB} {cpus}; then "
        'printf "%s %s %s %s %s\\n" "$MEMGUARD_EFFECTIVE_RAM_GB" "$MEMGUARD_SLOTS" '
        '"$MEMGUARD_MAX" "$MEMGUARD_THREADS" "$MEMGUARD_RESERVE_GB"; '
        'else printf "%s\\n" "$MEMGUARD_BUDGET_ERROR"; exit 1; fi',
        overrides=overrides,
    )


class MemoryBudgetTests(unittest.TestCase):
    def test_host_worker_cgroup_minimum(self) -> None:
        for host, worker, limit, expected in (
            (256, 100, "max", 100),
            (64, 100, "max", 64),
            (256, 100, str(32 * GIB), 32),
            (256, 32, str(100 * GIB), 32),
            (64, 0, "max", 64),
            (64, 0, "9223372036854771712", 64),
        ):
            with self.subTest(host=host, worker=worker, limit=limit):
                worker_arg = str(worker * GIB) if worker else ""
                result = shell(
                    f'memguard_effective_bytes {host * GIB} "{worker_arg}"',
                    stdin=f"{limit} 0\n",
                )
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(int(result.stdout), expected * GIB)

    def test_fractional_budget_rounds_down(self) -> None:
        result = shell(
            f"bytes=$(memguard_effective_bytes {256 * GIB} {100 * GIB + GIB // 2}); "
            'memguard_budget_defaults "$bytes" 48; echo "$MEMGUARD_EFFECTIVE_RAM_GB"'
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "100")

    def test_100_gib_worker_does_not_advertise_host_sized_slots(self) -> None:
        result = defaults(100)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "100 3 25G 16 25")

    def test_small_worker_and_cpu_defaults(self) -> None:
        for gib, cpus, expected in ((32, 48, "32 1 16G 48 16"), (8, 2, "8 1 4G 2 4")):
            with self.subTest(gib=gib, cpus=cpus):
                result = defaults(gib, cpus=cpus)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), expected)

    def test_bare_host_keeps_existing_64_gib_defaults(self) -> None:
        self.assertEqual(defaults(64, cpus=16).stdout.strip(), "64 2 24G 8 16")

    def test_invalid_overrides_reject_without_arithmetic_errors(self) -> None:
        cases = (
            {"MEMGUARD_SLOTS": "0"},
            {"MEMGUARD_SLOTS": "-1"},
            {"MEMGUARD_SLOTS": "bad"},
            {"MEMGUARD_SLOTS": ""},
            {"MEMGUARD_SLOTS": "08"},
            {"MEMGUARD_SLOTS": "999999999999999999999999"},
            {"MEMGUARD_JOB_GB": "0"},
            {"MEMGUARD_JOB_GB": "1+1"},
            {"MEMGUARD_RESERVE_GB": "100"},
            {"MEMGUARD_RESERVE_GB": "-1"},
            {"MEMGUARD_THREADS": "0"},
            {"LEAN_NUM_THREADS": "0"},
            {"MEMGUARD_MAX": "0G"},
            {"MEMGUARD_MAX": "infinity"},
            {"MEMGUARD_MAX": "999999999999999999T"},
            {"MEMGUARD_MIN_AVAILABLE_GB": "101"},
            {"MEMGUARD_SWAP_MAX": "infinity"},
            {"MEMGUARD_SLOTS": "9", "MEMGUARD_MAX": "26G"},
        )
        for overrides in cases:
            with self.subTest(overrides=overrides):
                result = defaults(100, overrides=overrides)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertTrue(result.stdout.strip())
                self.assertNotIn("division by 0", result.stderr)
                self.assertNotIn("syntax error", result.stderr)

    def test_explicit_budget_at_boundary_and_sub_gib_caps(self) -> None:
        for overrides in (
            {"MEMGUARD_SLOTS": "3", "MEMGUARD_MAX": "25G"},
            {"MEMGUARD_SLOTS": "4", "MEMGUARD_MAX": "19200M"},
            {"MEMGUARD_SLOTS": "4", "MEMGUARD_MAX": "512M", "MEMGUARD_SWAP_MAX": "1G"},
        ):
            with self.subTest(overrides=overrides):
                result = defaults(100, overrides=overrides)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_invalid_worker_limits(self) -> None:
        for worker in ("0", "-1", "bad", "32G", "999999999999999999999"):
            with self.subTest(worker=worker):
                self.assertNotEqual(
                    shell(f'memguard_effective_bytes {256 * GIB} "{worker}"').returncode, 0
                )
        self.assertNotEqual(shell("memguard_budget_defaults 100 48").returncode, 0)

    def test_per_command_cap_accounts_for_other_slots(self) -> None:
        for cap, expected in (("25G", 0), ("26G", 1), ("bad", 1), ("0", 1)):
            with self.subTest(cap=cap):
                result = shell(
                    f'memguard_budget_defaults {100 * GIB} 48; memguard_validate_cap "{cap}"'
                )
                self.assertEqual(result.returncode, expected, result.stderr)

    def test_simultaneous_requested_caps_cannot_reuse_unused_budget(self) -> None:
        # Three independent requests only evaluate arithmetic, with no backend,
        # slot service, large allocation or memory enforcement claim.
        for reserve, cap, cap_bytes, expected in (
            (25, "73G", 73 * GIB, 1),
            (25, "25G", 25 * GIB, 0),
            (24, "26G", 26 * GIB, 1),
            (24, "25G", 25 * GIB, 0),
            (25, "512M", GIB // 2, 0),
        ):
            with self.subTest(reserve=reserve, cap=cap):
                overrides = {
                    "MEMGUARD_SLOTS": "3",
                    "MEMGUARD_MAX": "1G",
                    "MEMGUARD_RESERVE_GB": str(reserve),
                }
                code = (
                    f"memguard_budget_defaults {100 * GIB} 48 || exit 99; "
                    f'memguard_validate_cap "{cap}"'
                )
                with ThreadPoolExecutor(max_workers=3) as pool:
                    requests = [pool.submit(shell, code, overrides=overrides) for _ in range(3)]
                    results = [request.result() for request in requests]
                accepted_total = sum(cap_bytes for result in results if result.returncode == 0)
                self.assertLessEqual(accepted_total, (100 - reserve) * GIB)
                self.assertEqual([result.returncode for result in results], [expected] * 3)

    def test_per_slot_byte_quotient_does_not_spend_remainder(self) -> None:
        usable = 76 * GIB
        allowance = usable // 3
        overrides = {"MEMGUARD_SLOTS": "3", "MEMGUARD_MAX": "1G", "MEMGUARD_RESERVE_GB": "24"}
        for cap_bytes, expected in ((allowance, 0), (allowance + 1, 1), (26 * GIB, 1)):
            with self.subTest(cap_bytes=cap_bytes):
                result = shell(
                    f"memguard_budget_defaults {100 * GIB} 48 || exit 99; "
                    f"memguard_validate_cap {cap_bytes}",
                    overrides=overrides,
                )
                self.assertEqual(result.returncode, expected, result.stderr)
        self.assertLessEqual(3 * allowance, usable)
        self.assertGreater(3 * (allowance + 1), usable)

    def test_single_slot_override_can_use_valid_remaining_budget(self) -> None:
        overrides = {"MEMGUARD_SLOTS": "1", "MEMGUARD_MAX": "1G"}
        for cap, expected in (("75G", 0), ("76G", 1), ("512M", 0)):
            with self.subTest(cap=cap):
                result = shell(
                    f"memguard_budget_defaults {100 * GIB} 48 || exit 99; "
                    f'memguard_validate_cap "{cap}"',
                    overrides=overrides,
                )
                self.assertEqual(result.returncode, expected, result.stderr)

    def test_headroom_uses_finite_ancestor_usage(self) -> None:
        result = shell(
            f"memguard_available_gb {200 * GIB} {100 * GIB}",
            stdin=f"max 0\n{80 * GIB} {75 * GIB}\n{100 * GIB} {20 * GIB}\n",
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "5")
        result = shell(f"memguard_available_gb {50 * GIB} {32 * GIB}")
        self.assertEqual(result.stdout.strip(), "32")
        self.assertEqual(
            shell(f"memguard_available_gb {50 * GIB} {32 * GIB}", stdin="100 101\n").stdout.strip(),
            "0",
        )
        self.assertNotEqual(
            shell(f"memguard_available_gb {50 * GIB} {32 * GIB}", stdin="100 bad\n").returncode,
            0,
        )

    def test_cgroup_mount_and_ancestor_fixtures(self) -> None:
        for version, root in (("v2", "/"), ("v1", "/group"), ("v2", "/..")):
            with self.subTest(version=version, root=root), tempfile.TemporaryDirectory() as temp:
                base = Path(temp)
                proc = base / "proc"
                (proc / "self").mkdir(parents=True)
                mount = base / "controller space"
                leaf = mount / "job"
                leaf.mkdir(parents=True)
                limit = "memory.max" if version == "v2" else "memory.limit_in_bytes"
                current = "memory.current" if version == "v2" else "memory.usage_in_bytes"
                (mount / limit).write_text(f"{32 * GIB}\n")
                (mount / current).write_text(f"{30 * GIB}\n")
                (leaf / limit).write_text("max\n" if version == "v2" else f"{100 * GIB}\n")
                (leaf / current).write_text("0\n")
                cg = "0::/job\n" if version == "v2" else "7:cpu,memory:/group/job\n"
                (proc / "self/cgroup").write_text(cg)
                mount_text = str(mount).replace(" ", r"\040")
                fs = "cgroup2 cgroup2 rw" if version == "v2" else "cgroup cgroup rw,memory"
                (proc / "self/mountinfo").write_text(f"1 2 0:3 {root} {mount_text} rw - {fs}\n")
                result = shell(
                    f'memguard_cgroup_memory "{proc}" | memguard_effective_bytes {256 * GIB}'
                )
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(int(result.stdout), 32 * GIB)
                result = shell(
                    f'memguard_cgroup_memory "{proc}" | '
                    f"memguard_available_gb {200 * GIB} {100 * GIB}"
                )
                self.assertEqual(result.stdout.strip(), "2")

    def test_bad_per_command_cap_rejects_before_child(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            marker = Path(temp) / "child"
            env = environment(MEMGUARD_SLOTS="1", MEMGUARD_MAX="1G", LHL_DIST="elan")
            for cap in ("infinity", "0G", "999999999999999999T"):
                with self.subTest(cap=cap):
                    result = subprocess.run(
                        [
                            "bash",
                            str(SCRIPTS / "memguard.sh"),
                            "-m",
                            cap,
                            "sh",
                            "-c",
                            f"touch '{marker}'",
                        ],
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=10,
                        check=False,
                    )
                    self.assertEqual(result.returncode, 75, result.stdout + result.stderr)
                    self.assertIn("STOP", result.stderr)
                    self.assertFalse(marker.exists())

    def test_invalid_config_rejects_before_guard_or_lean_child(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            base = Path(temp)
            marker = base / "child"
            stubs = base / "bin"
            stubs.mkdir()
            for name in ("systemd-run", "elan", "lake", "lean"):
                stub = stubs / name
                stub.write_text(f'#!/bin/sh\nprintf child >> "{marker}"\nexit 0\n')
                stub.chmod(0o755)
            env = environment(
                MEMGUARD_SLOTS="0", LHL_DIST="elan", PATH=f"{stubs}:{os.environ['PATH']}"
            )
            for command, expected in (
                (["bash", str(SCRIPTS / "memguard.sh"), "sh", "-c", f"touch '{marker}'"], 75),
                (["bash", str(SCRIPTS / "preflight.sh"), "--lane", "breeze"], 3),
            ):
                result = subprocess.run(
                    command, env=env, capture_output=True, text=True, timeout=10, check=False
                )
                self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
                self.assertIn("STOP", result.stdout + result.stderr)
                self.assertFalse(marker.exists(), "invalid budget started a child")


if __name__ == "__main__":
    unittest.main()
