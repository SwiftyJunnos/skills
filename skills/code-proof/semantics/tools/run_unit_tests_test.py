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

"""Unit tests for `tools/run_unit_tests.py` and `ci/check.sh`'s cancellation
cleanup trap:
- sending SIGTERM to a `ci/check.sh`-trap parent while a Python test child and
  its grandchild subprocess are active exits 143, keeps `$tmp` intact until the
  child finishes exiting, stops and waits for both child and grandchild before
  removing `$tmp`, and leaves zero surviving test processes;
- a child and grandchild that ignore SIGTERM are escalated to SIGKILL and still
  exit before `$tmp` is removed;
- defense-in-depth: if the coordinator itself is SIGKILL'd while a worker is
  active, `_cleanup` kills and waits for the recorded `.pgid` process group
  before removing `$tmp`;
- normal parallel execution respects `--jobs`, replays banners in deterministic
  declaration order, and writes zero `__pycache__` into the source tree;
- fail-closed propagation reports non-zero exits (single script, second script
  in a multi-script group, and signal-killed worker).

Needs no compiler. Standard library only.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
RUNNER = os.path.join(HERE, "run_unit_tests.py")
CHECK_SH = os.path.join(REPO, "ci", "check.sh")


def pid_alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False
    except PermissionError:
        return True


def extract_check_sh_trap() -> str:
    with open(CHECK_SH) as f:
        text = f.read()
    m = re.search(
        r'^tmp=\n_bg_pid=\n_cleanup\(\) \{.*?^tmp=\$\(mktemp -d\) \|\| exit 1',
        text,
        re.M | re.S,
    )
    assert m is not None, "could not locate _cleanup trap block in ci/check.sh"
    return m.group(0)


class RunUnitTestsTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.mkdtemp(prefix="lhl-rut-")
        self.addCleanup(shutil.rmtree, self.tmp, True)

    def _run_cancel_scenario(
        self,
        *,
        ignore_sigterm: bool = False,
        verify_scratch_while_stopping: bool = False,
        kill_coordinator_first: bool = False,
        leave_prior_child: bool = False,
        grace_secs: float = 0.5,
    ) -> None:
        pids_file = os.path.join(self.tmp, "pids.json")
        scratch_path_file = os.path.join(self.tmp, "scratch.path")
        order_file = os.path.join(self.tmp, "scratch_during_stop.txt")
        script_path = os.path.join(self.tmp, "child_test.py")

        if ignore_sigterm:
            term_setup = "signal.signal(signal.SIGTERM, signal.SIG_IGN)\n"
            gc_prefix = "signal.signal(signal.SIGTERM, signal.SIG_IGN); "
        elif verify_scratch_while_stopping:
            term_setup = (
                "def _on_term(_s, _f):\n"
                "    time.sleep(0.25)\n"
                f"    with open({scratch_path_file!r}) as sf:\n"
                "        sc = sf.read().strip()\n"
                f"    with open({order_file!r}, 'w') as of:\n"
                "        of.write('EXISTED' if os.path.isdir(sc) else 'GONE')\n"
                "    sys.exit(143)\n"
                "signal.signal(signal.SIGTERM, _on_term)\n"
            )
            gc_prefix = ""
        else:
            term_setup = ""
            gc_prefix = ""

        with open(script_path, "w") as f:
            f.write(
                "import json, os, signal, subprocess, sys, time\n"
                f"{term_setup}"
                "gc = subprocess.Popen([sys.executable, '-c', "
                f"\"import signal, time; {gc_prefix}time.sleep(60)\"])\n"
                f"with open({pids_file!r}, 'w') as out:\n"
                "    json.dump({'child': os.getpid(), 'grandchild': gc.pid, 'pgid': os.getpgrp()}, out)\n"
                "time.sleep(60)\n"
            )
        prior_pid_file = os.path.join(self.tmp, "prior.pid")
        scripts = [script_path]
        labels = ["cancel-test"]
        if leave_prior_child:
            prior = os.path.join(self.tmp, "prior.py")
            with open(prior, "w") as f:
                f.write(
                    "import subprocess, sys\n"
                    "from pathlib import Path\n"
                    "child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\n"
                    f"Path({prior_pid_file!r}).write_text(str(child.pid))\n"
                )
            scripts.insert(0, prior)
            labels.insert(0, "prior")
        manifest = os.path.join(self.tmp, "manifest.json")
        with open(manifest, "w") as f:
            json.dump(
                {
                    "suites": [
                        {
                            "title": "cancel-test",
                            "scripts": scripts,
                            "fail_names": labels,
                        }
                    ]
                },
                f,
            )

        trap_block = extract_check_sh_trap()
        harness = os.path.join(self.tmp, "harness.sh")
        with open(harness, "w") as f:
            f.write(
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                f"{trap_block}\n"
                f'printf "%s\\n" "$tmp" > "{scratch_path_file}"\n'
                f'"{sys.executable}" "{RUNNER}" '
                f'--manifest "{manifest}" '
                '--unit-dir "$tmp/cxx-units" '
                '--pycache-dir "$tmp/cxx-units-pycache" '
                '--pid-file "$tmp/unit-runner.pid" '
                f'--jobs 2 --grace-secs {grace_secs} &\n'
                "_bg_pid=$!\n"
                'wait "$_bg_pid"\n'
            )

        parent = subprocess.Popen(
            ["bash", harness],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        pids: dict[str, int] | None = None
        try:
            deadline = time.monotonic() + 15.0
            while time.monotonic() < deadline:
                if os.path.isfile(pids_file) and os.path.getsize(pids_file) > 0:
                    try:
                        with open(pids_file) as pf:
                            pids = json.load(pf)
                        break
                    except ValueError:
                        pass
                self.assertIsNone(parent.poll(), "harness exited before child started")
                time.sleep(0.05)
            self.assertIsNotNone(pids, "timed out waiting for child + grandchild to start")
            assert pids is not None
            with open(scratch_path_file) as sf:
                scratch = sf.read().strip()
            self.assertTrue(pid_alive(pids["child"]))
            self.assertTrue(pid_alive(pids["grandchild"]))

            if kill_coordinator_first:
                with open(os.path.join(scratch, "unit-runner.pid")) as rpf:
                    coord_pid = int(rpf.read().strip())
                os.kill(coord_pid, signal.SIGKILL)
                # Parent's `wait` returns 137 -> EXIT trap `_cleanup` must still
                # stop and wait for the recorded `.pgid` group before removing scratch.
                parent.communicate(timeout=15.0)
                self.assertNotEqual(parent.returncode, 0)
            else:
                parent.send_signal(signal.SIGTERM)
                parent.communicate(timeout=15.0)
                self.assertEqual(parent.returncode, 143, f"expected exit 143, got {parent.returncode}")

            # Immediately after parent exits, scratch must be removed AND neither
            # child nor grandchild may still be running.
            self.assertFalse(os.path.exists(scratch), f"scratch dir survived: {scratch}")
            self.assertFalse(pid_alive(pids["child"]), f"child {pids['child']} survived")
            self.assertFalse(pid_alive(pids["grandchild"]), f"grandchild {pids['grandchild']} survived")
            if leave_prior_child:
                with open(prior_pid_file) as pf:
                    prior_pid = int(pf.read())
                self.assertFalse(pid_alive(prior_pid), f"prior step's child {prior_pid} survived")
            if verify_scratch_while_stopping:
                with open(order_file) as of:
                    self.assertEqual(of.read().strip(), "EXISTED")
        finally:
            if parent.poll() is None:
                parent.kill()
                parent.communicate(timeout=5.0)
            else:
                for stream in (parent.stdout, parent.stderr):
                    if stream is not None:
                        stream.close()
            if pids is not None:
                for p in (pids["child"], pids["grandchild"]):
                    try:
                        os.kill(p, signal.SIGKILL)
                    except ProcessLookupError:
                        pass

            if leave_prior_child and os.path.isfile(prior_pid_file):
                with open(prior_pid_file) as pf:
                    prior_pid = int(pf.read())
                try:
                    os.kill(prior_pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass

    def test_cancellation_stops_descendants_of_completed_steps(self) -> None:
        self._run_cancel_scenario(leave_prior_child=True)

    def test_sigterm_stops_child_and_grandchild_before_scratch_cleanup(self) -> None:
        self._run_cancel_scenario(verify_scratch_while_stopping=True)

    def test_sigterm_escalates_to_sigkill_for_unresponsive_child_and_grandchild(self) -> None:
        self._run_cancel_scenario(ignore_sigterm=True, grace_secs=0.3)

    def test_cleanup_reaps_pgid_files_when_coordinator_is_sigkilled(self) -> None:
        self._run_cancel_scenario(kill_coordinator_first=True)

    def test_parallel_ordering_jobs_limit_and_zero_source_pycache(self) -> None:
        src_dir = os.path.join(self.tmp, "src")
        os.makedirs(src_dir)
        helper_mod = os.path.join(src_dir, "helper_mod.py")
        with open(helper_mod, "w") as f:
            f.write("VAL = 42\n")
        suites = []
        for k in range(4):
            sp = os.path.join(src_dir, f"s{k}.py")
            with open(sp, "w") as f:
                f.write(
                    f"import sys; sys.path.insert(0, {src_dir!r}); "
                    f"import helper_mod; print('suite', {k}, helper_mod.VAL)\n"
                )
            suites.append({"title": f"title-{k}", "scripts": [sp], "fail_names": [f"f{k}"]})
        manifest = os.path.join(self.tmp, "m_ok.json")
        with open(manifest, "w") as f:
            json.dump({"lpt": [3, 2, 1, 0], "suites": suites}, f)
        env = {k: v for k, v in os.environ.items() if k != "PYTHONDONTWRITEBYTECODE"}
        p = subprocess.run(
            [
                sys.executable,
                RUNNER,
                "--manifest",
                manifest,
                "--unit-dir",
                os.path.join(self.tmp, "u_ok"),
                "--pycache-dir",
                os.path.join(self.tmp, "pc_ok"),
                "--jobs",
                "2",
                "--precompile",
                helper_mod,
            ],
            capture_output=True,
            text=True,
            env=env,
            timeout=30,
        )
        self.assertEqual(p.returncode, 0, p.stderr)
        banners = [line for line in p.stdout.splitlines() if line.startswith("== ")]
        self.assertEqual(banners, [f"== title-{k}" for k in range(4)])
        self.assertFalse(os.path.exists(os.path.join(src_dir, "__pycache__")))

    def test_fail_closed_single_second_in_group_and_sigkill(self) -> None:
        s_ok = os.path.join(self.tmp, "ok.py")
        s_fail7 = os.path.join(self.tmp, "fail7.py")
        s_fail3 = os.path.join(self.tmp, "fail3.py")
        s_kill = os.path.join(self.tmp, "kill9.py")
        with open(s_ok, "w") as f:
            f.write("print('ok')\n")
        with open(s_fail7, "w") as f:
            f.write("import sys; sys.exit(7)\n")
        with open(s_fail3, "w") as f:
            f.write("import sys; sys.exit(3)\n")
        with open(s_kill, "w") as f:
            f.write("import os, signal; os.kill(os.getpid(), signal.SIGKILL)\n")

        cases = [
            (
                "single",
                [
                    {"title": "t0", "scripts": [s_fail7], "fail_names": ["first"]},
                    {"title": "t1", "scripts": [s_ok], "fail_names": ["second"]},
                ],
                "ci/check.sh: FAIL: first (exit 7)",
            ),
            (
                "second",
                [
                    {
                        "title": "t0",
                        "scripts": [s_ok, s_fail3],
                        "fail_names": ["def names", "def names migration"],
                    }
                ],
                "ci/check.sh: FAIL: def names migration (exit 3)",
            ),
            (
                "sigkill",
                [{"title": "t0", "scripts": [s_kill], "fail_names": ["killed_suite"]}],
                "ci/check.sh: FAIL: killed_suite (exit 137)",
            ),
        ]
        for tag, suites, expect_err in cases:
            manifest = os.path.join(self.tmp, f"m_{tag}.json")
            with open(manifest, "w") as f:
                json.dump({"suites": suites}, f)
            p = subprocess.run(
                [
                    sys.executable,
                    RUNNER,
                    "--manifest",
                    manifest,
                    "--unit-dir",
                    os.path.join(self.tmp, f"u_{tag}"),
                    "--pycache-dir",
                    os.path.join(self.tmp, f"pc_{tag}"),
                    "--jobs",
                    "2",
                ],
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(p.returncode, 1, (tag, p.stderr))
            self.assertIn(expect_err, p.stderr, (tag, p.stderr))


if __name__ == "__main__":
    unittest.main()
