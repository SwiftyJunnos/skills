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

"""Run independent Python unit test groups in parallel with deterministic output
and process-group cancellation cleanup.

Each suite group runs in its own session / process group (`start_new_session`),
with shared bytecode pre-compiled once into a scratch `PYTHONPYCACHEPREFIX` so
zero `__pycache__` files are created inside the repository. On `SIGTERM`,
`SIGINT`, or `SIGHUP`, every active worker process group (the test script and
all of its child/grandchild subprocesses) receives `SIGTERM`, is waited on for
a grace window, and is escalated to `SIGKILL` until no process in any group
survives — before this runner exits (so the caller's scratch directory is never
deleted while a test process is still alive).

Standard library only.
"""

from __future__ import annotations

import argparse
import json
import os
import signal
import subprocess
import sys
import time
from dataclasses import dataclass


@dataclass
class Suite:
    index: int
    title: str
    scripts: list[str]
    fail_names: list[str]


@dataclass
class Running:
    suite: Suite
    step_idx: int
    proc: subprocess.Popen[bytes]
    pgid: int
    log_file: object
    log_path: str
    pgid_path: str
    t0: float


@dataclass
class Done:
    rc: int
    elapsed_s: int
    fail_label: str
    log_path: str


def group_alive(pgid: int) -> bool:
    """Whether any process in process group `pgid` still exists."""
    try:
        os.killpg(pgid, 0)
        return True
    except ProcessLookupError:
        return False
    except PermissionError:
        return True


def signal_group(pgid: int, sig: int) -> None:
    try:
        os.killpg(pgid, sig)
    except ProcessLookupError:
        pass
    except PermissionError:
        pass


def precompile(pycache_dir: str, paths: list[str]) -> None:
    """Compile shared modules once into `pycache_dir` (never into the repo)."""
    if not paths:
        return
    env = {k: v for k, v in os.environ.items() if k != "PYTHONDONTWRITEBYTECODE"}
    env["PYTHONPYCACHEPREFIX"] = pycache_dir
    code = (
        "import py_compile, sys\n"
        "for p in sys.argv[1:]:\n"
        "    py_compile.compile(p, doraise=False)\n"
    )
    subprocess.run([sys.executable, "-c", code, *paths], env=env, check=False)


def stop_all(active: dict[int, Running], grace_s: float) -> None:
    """Stop every active worker process group (SIGTERM -> grace wait -> SIGKILL)
    and wait until every worker and descendant has exited and been reaped."""
    if not active:
        return
    for r in active.values():
        signal_group(r.pgid, signal.SIGTERM)
    deadline = time.monotonic() + grace_s
    while active and time.monotonic() < deadline:
        reaped = []
        for idx, r in active.items():
            r.proc.poll()
            if r.proc.returncode is not None and not group_alive(r.pgid):
                reaped.append(idx)
        for idx in reaped:
            r = active.pop(idx)
            _close_running(r)
        if active:
            time.sleep(0.05)
    if active:
        for r in active.values():
            signal_group(r.pgid, signal.SIGKILL)
        kill_deadline = time.monotonic() + 5.0
        while active and time.monotonic() < kill_deadline:
            reaped = []
            for idx, r in active.items():
                r.proc.poll()
                if r.proc.returncode is not None and not group_alive(r.pgid):
                    reaped.append(idx)
            for idx in reaped:
                r = active.pop(idx)
                _close_running(r)
            if active:
                time.sleep(0.05)
        for idx in list(active):
            r = active.pop(idx)
            try:
                r.proc.wait(timeout=1.0)
            except subprocess.TimeoutExpired:
                pass
            _close_running(r)


def _close_running(r: Running) -> None:
    try:
        r.log_file.close()  # type: ignore[attr-defined]
    except OSError:
        pass
    if not group_alive(r.pgid):
        try:
            os.unlink(r.pgid_path)
        except OSError:
            pass


def launch_step(
    suite: Suite,
    step_idx: int,
    unit_dir: str,
    worker_env: dict[str, str],
    t0: float,
) -> Running:
    log_path = os.path.join(unit_dir, f"{suite.index}.log")
    pgid_path = os.path.join(unit_dir, f"{suite.index}.{step_idx}.pgid")
    log_file = open(log_path, "ab" if step_idx else "wb")
    script = suite.scripts[step_idx]
    proc = subprocess.Popen(
        [sys.executable, script],
        stdout=log_file,  # type: ignore[arg-type]
        stderr=subprocess.STDOUT,
        env=worker_env,
        start_new_session=True,
    )
    with open(pgid_path, "w") as f:
        f.write(f"{proc.pid}\n")
    return Running(
        suite=suite,
        step_idx=step_idx,
        proc=proc,
        pgid=proc.pid,
        log_file=log_file,
        log_path=log_path,
        pgid_path=pgid_path,
        t0=t0,
    )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--manifest", required=True, help="JSON suite manifest path")
    ap.add_argument("--unit-dir", required=True, help="Per-suite log/pgid scratch dir")
    ap.add_argument("--pycache-dir", required=True, help="Scratch PYTHONPYCACHEPREFIX")
    ap.add_argument("--pid-file", default="", help="Write this coordinator's PID here")
    ap.add_argument("--jobs", type=int, default=1, help="Max concurrent workers")
    ap.add_argument("--phase-start", type=int, default=0, help="Caller $SECONDS at phase start")
    ap.add_argument("--grace-secs", type=float, default=2.0, help="SIGTERM->SIGKILL grace window")
    ap.add_argument("--precompile", action="append", default=[], help="Module path to pre-compile")
    a = ap.parse_args(argv)

    os.makedirs(a.unit_dir, exist_ok=True)
    os.makedirs(a.pycache_dir, exist_ok=True)
    if a.pid_file:
        with open(a.pid_file, "w") as f:
            f.write(f"{os.getpid()}\n")

    cancelled: list[int] = [0]

    def on_signal(signum: int, _frame: object) -> None:
        if not cancelled[0]:
            cancelled[0] = signum

    for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(sig, on_signal)

    with open(a.manifest) as f:
        data = json.load(f)

    suites = [
        Suite(
            index=i,
            title=entry["title"],
            scripts=list(entry["scripts"]),
            fail_names=list(entry["fail_names"]),
        )
        for i, entry in enumerate(data["suites"])
    ]
    for s in suites:
        if not s.scripts or len(s.scripts) != len(s.fail_names):
            print(f"ci/check.sh: FAIL: run_unit_tests: bad suite {s.index}", file=sys.stderr)
            return 1

    lpt = list(data.get("lpt", []))
    order: list[int] = []
    seen: set[int] = set()
    for i in lpt:
        if 0 <= i < len(suites) and i not in seen:
            order.append(i)
            seen.add(i)
    for i in range(len(suites)):
        if i not in seen:
            order.append(i)
            seen.add(i)

    phase_t0 = time.monotonic()
    precompile(a.pycache_dir, a.precompile)
    if cancelled[0]:
        return 128 + cancelled[0]

    worker_env = {k: v for k, v in os.environ.items() if k != "PYTHONDONTWRITEBYTECODE"}
    worker_env["PYTHONPYCACHEPREFIX"] = a.pycache_dir

    jobs = max(1, a.jobs)
    queue = list(order)
    active: dict[int, Running] = {}
    done: dict[int, Done] = {}

    try:
        while (queue or active) and not cancelled[0]:
            while queue and len(active) < jobs and not cancelled[0]:
                idx = queue.pop(0)
                active[idx] = launch_step(
                    suites[idx], 0, a.unit_dir, worker_env, time.monotonic()
                )
            if cancelled[0]:
                break
            progressed = False
            for idx in list(active):
                r = active[idx]
                rc = r.proc.poll()
                if rc is None:
                    continue
                progressed = True
                if cancelled[0]:
                    break
                # Reaping the script does not reap its children. Stop any
                # surviving group before releasing this slot or advancing.
                if group_alive(r.pgid):
                    stop_all({idx: r}, a.grace_secs)
                else:
                    _close_running(r)
                active.pop(idx)
                if cancelled[0]:
                    break
                if rc == 0 and r.step_idx + 1 < len(r.suite.scripts):
                    active[idx] = launch_step(
                        r.suite, r.step_idx + 1, a.unit_dir, worker_env, r.t0
                    )
                    continue
                norm_rc = (128 - rc) if rc < 0 else rc
                done[idx] = Done(
                    rc=norm_rc,
                    elapsed_s=int(time.monotonic() - r.t0),
                    fail_label=r.suite.fail_names[r.step_idx],
                    log_path=r.log_path,
                )
            if not progressed and active and not cancelled[0]:
                time.sleep(0.05)
    finally:
        if active:
            stop_all(active, a.grace_secs)

    if cancelled[0]:
        return 128 + cancelled[0]

    phase_elapsed = int(time.monotonic() - phase_t0)
    total_s = a.phase_start + phase_elapsed
    first_fail: tuple[str, int] | None = None
    for s in suites:
        sys.stdout.write(f"\n== {s.title}\n")
        d = done.get(s.index)
        if d is not None and os.path.isfile(d.log_path):
            sys.stdout.flush()
            with open(d.log_path, "rb") as lf:
                sys.stdout.buffer.write(lf.read())
            sys.stdout.buffer.flush()
        sec = str(d.elapsed_s) if d is not None else "?"
        sys.stdout.write(
            f"  ({sec}s elapsed in parallel; phase {phase_elapsed}s, total {total_s}s)\n"
        )
        rc = d.rc if d is not None else 1
        if rc != 0 and first_fail is None:
            first_fail = (d.fail_label if d is not None else s.fail_names[0], rc)
    sys.stdout.flush()

    if first_fail is not None:
        print(f"ci/check.sh: FAIL: {first_fail[0]} (exit {first_fail[1]})", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
