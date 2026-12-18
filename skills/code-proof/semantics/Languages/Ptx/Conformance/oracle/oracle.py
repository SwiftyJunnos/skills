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

"""Run PTX conformance programs on a GPU through the CUDA driver API.

    oracle.py --out RESULTS.json PROGRAM.ptx ...

Standard library only (`ctypes` on `libcuda.so.1`). For each program: read its launch
(`spec.py`), load the PTX with the driver's JIT, launch it, and record the outcome
(`spec.render`), plus the GPU's `ex2.approx.ftz.f32` on the inputs the program lists
(measured by a separate probe kernel). The results also record the device, its compute
capability and the driver version.

The pin (`../../oracle.toml`) is `sm_103a` on a GB300, assembled by nvJitLink 13.3. This
oracle assembles with the driver's JIT (`cuModuleLoadDataEx`), not the pinned nvJitLink,
so its results are always marked `"pinned_oracle": false` (`device_is_pin` says whether
the GPU was the pinned one): a pre-check, not evidence of agreement with the pin. On a
GPU other than the pin the programs' `.target sm_103a` is rewritten to the device's
architecture. A program the driver cannot load is `ASM-FAIL` with the JIT's log. Each
case records the sha256 of the program text it ran, so `../difftest.py` can refuse
results recorded for a different version of a program.

`gpu-run.sh` (next to this file) runs this on a GPU, locally or over ssh, and stores the
results under `../results/`; nothing in CI runs it.

Outcomes: `OK ...` (`spec.render`), `EXC launch` (the driver refuses the launch), or
`EXC fault <error>` (the launch failed while running; the context is then reset).
"""

from __future__ import annotations

import argparse
import ctypes as C
import hashlib
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import spec as specmod  # noqa: E402

PIN_TARGET = "sm_103a"
PIN_CC = (10, 3)
PIN_NAME = "NVIDIA GB300"
# What assembles the PTX here; the pin's nvJitLink is not implemented yet.
ASSEMBLER = "driver JIT (cuModuleLoadDataEx)"


class CudaError(Exception):
    def __init__(self, what: str, code: int, name: str):
        super().__init__(f"{what}: {name} ({code})")
        self.name = name


class Driver:
    def __init__(self):
        self.lib = C.CDLL("libcuda.so.1")
        L = self.lib
        u64, vp, sz, i, u = C.c_uint64, C.c_void_p, C.c_size_t, C.c_int, C.c_uint
        sigs = {
            "cuInit": [u],
            "cuDeviceGet": [C.POINTER(i), i],
            "cuDeviceGetName": [C.c_char_p, i, i],
            "cuDeviceGetAttribute": [C.POINTER(i), i, i],
            "cuDriverGetVersion": [C.POINTER(i)],
            "cuDevicePrimaryCtxRetain": [C.POINTER(vp), i],
            "cuDevicePrimaryCtxReset_v2": [i],
            "cuCtxSetCurrent": [vp],
            "cuModuleLoadDataEx": [C.POINTER(vp), C.c_char_p, u, C.POINTER(i), C.POINTER(vp)],
            "cuModuleGetFunction": [C.POINTER(vp), vp, C.c_char_p],
            "cuModuleUnload": [vp],
            "cuMemAlloc_v2": [C.POINTER(u64), sz],
            "cuMemFree_v2": [u64],
            "cuMemcpyHtoD_v2": [u64, vp, sz],
            "cuMemcpyDtoH_v2": [vp, u64, sz],
            "cuLaunchKernel": [vp, u, u, u, u, u, u, u, vp, C.POINTER(vp), C.POINTER(vp)],
            "cuCtxSynchronize": [],
            "cuGetErrorName": [i, C.POINTER(C.c_char_p)],
        }
        for name, args in sigs.items():
            f = getattr(L, name)
            f.argtypes, f.restype = args, C.c_int
        self.call("cuInit", 0)
        self.dev = C.c_int()
        self.call("cuDeviceGet", C.byref(self.dev), 0)
        name = C.create_string_buffer(256)
        self.call("cuDeviceGetName", name, 256, self.dev)
        self.name = name.value.decode()
        major, minor, ver = C.c_int(), C.c_int(), C.c_int()
        self.call("cuDeviceGetAttribute", C.byref(major), 75, self.dev)
        self.call("cuDeviceGetAttribute", C.byref(minor), 76, self.dev)
        self.call("cuDriverGetVersion", C.byref(ver))
        self.cc, self.driver = (major.value, minor.value), ver.value
        self.retain()

    def call(self, name: str, *args):
        r = getattr(self.lib, name)(*args)
        if r != 0:
            s = C.c_char_p()
            self.lib.cuGetErrorName(r, C.byref(s))
            raise CudaError(name, r, (s.value or b"?").decode())

    def retain(self):
        self.ctx = C.c_void_p()
        self.call("cuDevicePrimaryCtxRetain", C.byref(self.ctx), self.dev)
        self.call("cuCtxSetCurrent", self.ctx)

    def reset(self):
        self.call("cuDevicePrimaryCtxReset_v2", self.dev)
        self.retain()

    def load(self, ptx: str):
        """Load PTX with the driver's JIT: the module, or (None, the JIT's error log)."""
        log = C.create_string_buffer(1 << 16)
        opts = (C.c_int * 2)(5, 6)  # CU_JIT_ERROR_LOG_BUFFER, ..._SIZE_BYTES
        vals = (C.c_void_p * 2)(C.cast(log, C.c_void_p), C.c_void_p(1 << 16))
        mod = C.c_void_p()
        r = self.lib.cuModuleLoadDataEx(C.byref(mod), ptx.encode() + b"\0", 2, opts, vals)
        if r != 0:
            s = C.c_char_p()
            self.lib.cuGetErrorName(r, C.byref(s))
            return None, f"{(s.value or b'?').decode()}: {log.value.decode(errors='replace')}"
        return mod, ""

    def function(self, mod, name: str):
        f = C.c_void_p()
        self.call("cuModuleGetFunction", C.byref(f), mod, name.encode())
        return f

    def alloc(self, data: bytes) -> int:
        p = C.c_uint64()
        self.call("cuMemAlloc_v2", C.byref(p), len(data))
        self.call("cuMemcpyHtoD_v2", p.value, C.c_char_p(data), len(data))
        return p.value

    def read(self, ptr: int, n: int) -> bytes:
        buf = C.create_string_buffer(n)
        self.call("cuMemcpyDtoH_v2", buf, ptr, n)
        return buf.raw

    def launch(self, f, grid: int, block: int, params: list[bytes]):
        holders = [C.create_string_buffer(p, len(p)) for p in params]
        argv = (C.c_void_p * len(holders))(*[C.cast(h, C.c_void_p) for h in holders])
        self.call("cuLaunchKernel", f, grid, 1, 1, block, 1, 1, 0, None, argv, None)


def target_for(cc: tuple[int, int]) -> str:
    return PIN_TARGET if cc == PIN_CC else f"sm_{cc[0]}{cc[1]}"


def retarget(ptx: str, target: str) -> str:
    out, n = re.subn(r"^\s*\.target\s+sm_103a\s*$", f".target {target}", ptx, flags=re.M)
    if n != 1:
        raise ValueError("expected exactly one `.target sm_103a` line")
    return out


EX2_PROBE = """\
.version 8.8
.target {target}
.address_size 64
.visible .entry ex2probe(.param .u64 pin, .param .u64 pout, .param .u32 n)
{{
\t.reg .pred %p<2>;
\t.reg .b32 %r<8>;
\t.reg .b64 %rd<6>;
\tld.param.u64 %rd1, [pin];
\tld.param.u64 %rd2, [pout];
\tld.param.u32 %r1, [n];
\tmov.u32 %r2, %ctaid.x;
\tmov.u32 %r3, %ntid.x;
\tmov.u32 %r4, %tid.x;
\tmad.lo.s32 %r5, %r2, %r3, %r4;
\tsetp.ge.u32 %p1, %r5, %r1;
\t@%p1 bra $L_done;
\tmul.wide.u32 %rd3, %r5, 4;
\tadd.s64 %rd4, %rd1, %rd3;
\tadd.s64 %rd5, %rd2, %rd3;
\tld.global.b32 %r6, [%rd4];
\tex2.approx.ftz.f32 %r7, %r6;
\tst.global.b32 [%rd5], %r7;
$L_done:
\tret;
}}
"""


def measure_ex2(d: Driver, target: str, inputs: list[int]) -> dict[int, int]:
    if not inputs:
        return {}
    mod, log = d.load(EX2_PROBE.format(target=target))
    if mod is None:
        raise RuntimeError(f"ex2 probe does not load: {log}")
    f = d.function(mod, "ex2probe")
    n = len(inputs)
    pin = d.alloc(b"".join(w.to_bytes(4, "little") for w in inputs))
    pout = d.alloc(bytes(4 * n))
    d.launch(f, (n + 255) // 256, 256,
             [pin.to_bytes(8, "little"), pout.to_bytes(8, "little"), n.to_bytes(4, "little")])
    d.call("cuCtxSynchronize")
    raw = d.read(pout, 4 * n)
    for p in (pin, pout):
        d.call("cuMemFree_v2", p)
    d.call("cuModuleUnload", mod)
    return {w: int.from_bytes(raw[4 * i:4 * i + 4], "little") for i, w in enumerate(inputs)}


def run_case(d: Driver, path: str, target: str) -> dict:
    text = open(path).read()
    sp = specmod.parse(text)
    name = re.search(r"\.entry\s+([A-Za-z_][\w$]*)", text).group(1)
    sha = hashlib.sha256(text.encode()).hexdigest()
    mod, log = d.load(retarget(text, target))
    if mod is None:
        return {"sha256": sha, "outcome": "ASM-FAIL", "log": log}
    f = d.function(mod, name)
    addrs = [d.alloc(b"".join(w.to_bytes(4, "little") for w in b.words)) for b in sp.bufs]
    result: dict = {"sha256": sha}
    try:
        d.launch(f, sp.grid, sp.block, [specmod.param_bytes(p, addrs) for p in sp.params])
    except CudaError as e:
        result["outcome"], result["error"] = "EXC launch", e.name
    else:
        try:
            d.call("cuCtxSynchronize")
        except CudaError as e:
            d.reset()
            return {"sha256": sha, "outcome": f"EXC fault {e.name}"}
        words = []
        for b, a in zip(sp.bufs, addrs):
            raw = d.read(a, b.size)
            words.append([int.from_bytes(raw[i:i + 4], "little") for i in range(0, b.size, 4)])
        result["outcome"] = specmod.render(sp, words)
        for name in sp.ex2_from:
            sp.ex2 += words[sp.buf_index(name)]
    for a in addrs:
        d.call("cuMemFree_v2", a)
    d.call("cuModuleUnload", mod)
    inputs = sorted(set(sp.ex2))
    result["ex2"] = {f"{k:#010x}": f"{v:#010x}" for k, v in measure_ex2(d, target, inputs).items()}
    return result


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("programs", nargs="+")
    a = ap.parse_args()
    d = Driver()
    target = target_for(d.cc)
    device_is_pin = d.cc == PIN_CC and d.name.startswith(PIN_NAME)
    report = {"device": d.name, "compute_capability": list(d.cc), "driver": d.driver,
              "target": target, "assembler": ASSEMBLER, "device_is_pin": device_is_pin,
              "pinned_oracle": False,
              "note": "pre-check: " + ("the pinned GPU" if device_is_pin else "a GPU other than the pin")
              + ", assembled by the driver's JIT, not the pinned nvJitLink; not oracle agreement",
              "cases": {}}
    for path in a.programs:
        report["cases"][os.path.basename(path)] = run_case(d, path, target)
        print(f"{os.path.basename(path)}: {report['cases'][os.path.basename(path)]['outcome'][:100]}",
              file=sys.stderr)
    with open(a.out, "w") as f:
        json.dump(report, f, indent=1)
        f.write("\n")


if __name__ == "__main__":
    main()
