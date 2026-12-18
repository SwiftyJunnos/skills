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

"""Measure, on the pinned compiler and the oracle's 8 MiB stack (hooks.STACK_BYTES),
how deep a recursive function of three frame sizes overflows, and compare the
bytes a frame with the frontend's model (swift2lhl.frames: the prologue's pushes
and `sub $N, %rsp`, plus the return address). Prints per shape the modelled
frame, the measured depth and the measured bytes a frame (stack / depth); exits 1
if a measurement exceeds the model plus swift2lhl.FRAME_SLACK. Not a gate (about a
minute); its output is quoted in README.md, Limits.

    frame_measure.py
"""

from __future__ import annotations

import os
import resource
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "Frontend"))
sys.path.insert(0, os.path.join(HERE, "oracle"))
import hooks  # noqa: E402
import swift2lhl  # noqa: E402
import toolchain  # noqa: E402


def program(nlocals: int) -> str:
    out = ["func d(_ p: Int, _ k: Int) -> Int {"]
    out += [f"    let v{i} = p &+ {i}" for i in range(nlocals)]
    out += ["    if k == 0 { return p }", "    let r = d(p &+ 1, k - 1)",
            "    return r &+ " + " &+ ".join(f"v{i}" for i in range(nlocals)), "}",
            "Swift.print(d(0, Swift.Int(Swift.CommandLine.arguments[1])!))"]
    return "\n".join(out) + "\n"


def main() -> None:
    toolchain.check()
    bad = 0
    with tempfile.TemporaryDirectory(prefix="swift-frames-") as t:
        for nl in (1, 60, 250):
            src, exe = os.path.join(t, "main.swift"), os.path.join(t, "prog")
            open(src, "w").write(program(nl))
            r = toolchain.build([src], exe)
            if r.returncode != 0:
                raise RuntimeError(r.stderr[-2000:])
            frame = swift2lhl.frames(exe)["$s4main1dyS2i_SitF"]
            lo, hi = 1, 4_000_000
            while lo < hi:
                m = (lo + hi + 1) // 2
                p = subprocess.run([exe, str(m)], capture_output=True, env=toolchain.env(), preexec_fn=hooks.limits)
                lo, hi = (m, hi) if p.returncode == 0 else (lo, m - 1)
            measured = hooks.STACK_BYTES // lo
            bad += measured > frame + swift2lhl.FRAME_SLACK
            print(f"{nl} locals: frame {frame} bytes modelled (+{swift2lhl.FRAME_SLACK} slack), "
                  f"overflow after {lo} calls, {measured} bytes a frame measured")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
