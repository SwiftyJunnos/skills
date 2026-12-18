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

"""Measure, on the pinned JVM (`java -ea`, default thread stack), how many nested
calls of a generated function overflow the stack, for three frame shapes, and
compare with `kt2lhl.frame_bytes` (the frontend's frame-size model). Prints, per
shape, (max_stack, max_locals), the measured overflow depth, the measured bytes a
frame (1 MB / depth) and the model's bytes; exits 1 if the model is ever below
the measurement. Not a gate (about a minute); its output is quoted in README.md,
Limits.

    frame_measure.py
"""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "Frontend"))
import classfile  # noqa: E402
import kt2lhl  # noqa: E402
import toolchain  # noqa: E402

PROBE = """public class Probe {
  public static void main(String[] a) throws Throwable {
    Class<?> c = Class.forName("ShapeKt");
    int n = Integer.parseInt(a[0]), lo = 1, hi = n, ok = 0;
    Class<?>[] ps = new Class<?>[Integer.parseInt(a[1])];
    java.util.Arrays.fill(ps, long.class);
    Object[] vs = new Object[ps.length];
    java.util.Arrays.fill(vs, 0L);
    while (lo <= hi) {
      int k = (lo + hi) / 2;
      try { c.getDeclaredMethod("d" + (n - k), ps).invoke(null, vs); ok = k; lo = k + 1; }
      catch (java.lang.reflect.InvocationTargetException e) {
        if (e.getCause() instanceof StackOverflowError) hi = k - 1; else throw e;
      }
    }
    System.out.println(ok);
  }
}
"""


def program(n: int, params: int, nlocals: int, nest: int) -> str:
    ps = ", ".join(f"p{i}: Long" for i in range(params))
    args = ", ".join(["p0 + 1L"] + [f"p{i}" for i in range(1, params)])
    out = []
    for i in range(n):
        out.append(f"fun d{i}({ps}): Long {{")
        out += [f"    val v{k} = p0 + {k}L" for k in range(nlocals)]
        e = f"d{i + 1}({args})" if i < n - 1 else "p0"
        for k in range(nest):
            e = f"(v{k % nlocals} + {e})"
        out.append(f"    return {e} + v0")
        out.append("}")
    return "\n".join(out) + "\n"


def main() -> None:
    toolchain.check()
    bad = 0
    with tempfile.TemporaryDirectory(prefix="frame-measure-") as t:
        with open(os.path.join(t, "Probe.java"), "w") as f:
            f.write(PROBE)
        subprocess.run([toolchain.javac(), "-d", t, os.path.join(t, "Probe.java")], check=True,
                       env=toolchain.env(), capture_output=True)
        for n, params, nlocals, nest in ((20000, 1, 1, 0), (3000, 1, 60, 50), (400, 32, 224, 199)):
            src = os.path.join(t, "Shape.kt")
            open(src, "w").write(program(n, params, nlocals, nest))
            r = toolchain.kotlinc(src, t)
            if r.returncode != 0:
                raise RuntimeError(r.stderr[-2000:])
            ms, ml = classfile.frames(open(os.path.join(t, "ShapeKt.class"), "rb").read())["d0"]
            cp = os.pathsep.join([t, *toolchain.runtime_classpath()])
            depth = int(subprocess.run([toolchain.java(), *toolchain.PIN["runtime_flags"], "-cp", cp, "Probe",
                                        str(n), str(params)], capture_output=True, text=True, check=True,
                                       env=toolchain.env()).stdout)
            measured = (1 << 20) // depth
            model = kt2lhl.frame_bytes(ms, ml)
            bad += model < measured
            print(f"max_stack={ms} max_locals={ml}: overflow after {depth} calls, "
                  f"{measured} bytes a frame measured, {model} modelled")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
