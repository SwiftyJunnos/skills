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

"""Fail-closed checks of `Frontend/ptx2lhl.py`.

Every program in `reject/` must be rejected (exit 3) with the reason its first line
names (`// expect-reject: <reason>`, a substring of the `REJECT` message); each is a near
miss of `BASELINE`, which must translate. Standard library only.

    python3 Languages/Ptx/Conformance/features_test.py
"""

import glob
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
FRONTEND = os.path.join(HERE, "..", "Frontend", "ptx2lhl.py")

BASELINE = """\
.version 8.8
.target sm_103a
.address_size 64

.visible .entry k(
	.param .u64 k_param_0
)
{
	.reg .b16 %rs<4>;
	.reg .b32 %r<4>;
	.reg .b64 %rd<4>;
	.reg .pred %p<2>;

	ld.param.u64 %rd1, [k_param_0];
	mov.b32 %r1, 0f3F800000;

	ret;
}
"""


def translate(path):
    return subprocess.run([sys.executable, FRONTEND, "--src", path, "--module", "T"],
                          capture_output=True, text=True)


def main() -> None:
    failures = []
    with tempfile.NamedTemporaryFile("w", suffix=".ptx", delete=False) as f:
        f.write(BASELINE)
    r = translate(f.name)
    os.unlink(f.name)
    if r.returncode != 0:
        failures.append(f"baseline: exit {r.returncode}: {r.stderr.strip()}")
    cases = sorted(glob.glob(os.path.join(HERE, "reject", "*.ptx")))
    for path in cases:
        with open(path) as f:
            first = f.readline()
        prefix = "// expect-reject: "
        if not first.startswith(prefix):
            failures.append(f"{os.path.basename(path)}: no expect-reject line")
            continue
        reason = first[len(prefix):].strip()
        r = translate(path)
        if r.returncode != 3 or reason not in r.stderr:
            failures.append(f"{os.path.basename(path)}: exit {r.returncode}, "
                            f"expected REJECT containing {reason!r}, got {r.stderr.strip()!r}")
    for msg in failures:
        print("FAIL", msg)
    print(f"{len(cases)} rejection programs, baseline translated; {len(failures)} failures")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
