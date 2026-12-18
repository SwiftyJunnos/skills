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

"""The launch of a PTX conformance program, read from its header comments.

Standard library only; shared by `oracle.py` (the GPU) and `../difftest.py` (Lean).

    // lhl-launch: grid=G block=B
    // lhl-buf: NAME SIZE [fill=0xWORD] [words=W,W,...] [fmt=F,F*N,...]
    // lhl-param: buf NAME | b32 V | u64 V | bytes N [ptr=NAME@OFF] [u64=V@OFF] [b32=V@OFF]
    // lhl-ex2: W W ...
    // lhl-ex2-from: NAME

Buffers are global allocations of SIZE bytes (a multiple of 16, at most 65536), filled
with the 32-bit word `fill` (default 0) and then `words` from the start. `fmt` gives the
format of the words from the start (`F*N`: `N` words of format `F`; the rest `b32`): `f32`
and `bf16x2` words hold floating-point results, compared up to NaN-ness (`normalize`): the
PTX ISA leaves NaN results unspecified. `b32` words are compared exactly. Parameters are
listed in the kernel's order: a buffer's address, a 32- or 64-bit scalar, or a by-value
byte array holding buffer addresses and scalars at offsets (little endian, the rest
zero). `lhl-ex2` lists the inputs of `ex2.approx.ftz.f32` the program uses, and
`lhl-ex2-from` names a buffer whose words after the launch are such inputs (a program
that computes them stores them there): the oracle measures the GPU's results on all of
them and the Lean side runs with that table.

The outcome is `OK NAME=[w,...] ...`: every buffer's 32-bit words (unsigned decimal)
after the launch, in declaration order. A program must not observe a buffer's address
except through accesses (addresses differ between the GPU and the interpreter) and must
not have undefined behaviour (the GPU does not report it).
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field


class SpecError(Exception):
    pass


FORMATS = ("b32", "f32", "bf16x2")


@dataclass
class Buf:
    name: str
    size: int
    words: list[int]  # all size // 4 initial words
    fmts: list[str] = field(default_factory=list)  # all size // 4 word formats


@dataclass
class Param:
    kind: str  # "buf", "b32", "u64", "bytes"
    value: object = None  # buffer index, scalar, or byte count
    fields: list[tuple[str, object, int]] = field(default_factory=list)  # (kind, value, offset)


@dataclass
class Spec:
    grid: int
    block: int
    bufs: list[Buf]
    params: list[Param]
    ex2: list[int]
    ex2_from: list[str] = field(default_factory=list)

    def buf_index(self, name: str) -> int:
        for i, b in enumerate(self.bufs):
            if b.name == name:
                return i
        raise SpecError(f"unknown buffer {name!r}")


def _int(tok: str, bits: int) -> int:
    v = int(tok, 0)
    if not -(1 << (bits - 1)) <= v < (1 << bits):
        raise SpecError(f"{tok} does not fit {bits} bits")
    return v % (1 << bits)


def parse(text: str) -> Spec:
    grid = block = None
    bufs: list[Buf] = []
    raw_params: list[list[str]] = []
    ex2: list[int] = []
    ex2_from: list[str] = []
    for line in text.splitlines():
        m = re.match(r"\s*//\s*lhl-([\w-]+):\s*(.*)", line)
        if not m:
            continue
        key, rest = m.group(1), m.group(2).split()
        if key == "launch":
            kv = dict(t.split("=", 1) for t in rest)
            grid, block = int(kv["grid"]), int(kv["block"])
        elif key == "buf":
            name, size = rest[0], int(rest[1], 0)
            if size <= 0 or size % 16 or size > 65536:
                raise SpecError(f"buffer {name}: size {size}")
            kv = dict(t.split("=", 1) for t in rest[2:])
            words = [_int(kv.get("fill", "0"), 32)] * (size // 4)
            given = [_int(w, 32) for w in kv["words"].split(",")] if "words" in kv else []
            if len(given) > len(words):
                raise SpecError(f"buffer {name}: more words than its size")
            words[: len(given)] = given
            fmts = []
            for item in kv["fmt"].split(",") if "fmt" in kv else []:
                f, _, n = item.partition("*")
                if f not in FORMATS:
                    raise SpecError(f"buffer {name}: format {f!r}")
                fmts += [f] * (int(n) if n else 1)
            if len(fmts) > len(words):
                raise SpecError(f"buffer {name}: more formats than words")
            bufs.append(Buf(name, size, words, fmts + ["b32"] * (len(words) - len(fmts))))
        elif key == "param":
            raw_params.append(rest)
        elif key == "ex2":
            ex2 += [_int(w, 32) for w in rest]
        elif key == "ex2-from":
            ex2_from += rest
        else:
            raise SpecError(f"unknown header lhl-{key}")
    if grid is None or not (1 <= grid <= 65535 and 1 <= block <= 1024):
        raise SpecError("lhl-launch: grid=G block=B missing or out of range")
    spec = Spec(grid, block, bufs, [], ex2, ex2_from)
    for name in ex2_from:
        spec.buf_index(name)
    for rest in raw_params:
        kind = rest[0]
        if kind == "buf":
            spec.params.append(Param("buf", spec.buf_index(rest[1])))
        elif kind in ("b32", "u64"):
            spec.params.append(Param(kind, _int(rest[1], 32 if kind == "b32" else 64)))
        elif kind == "bytes":
            n = int(rest[1], 0)
            fields = []
            for t in rest[2:]:
                fk, val = t.split("=", 1)
                v, off = val.rsplit("@", 1)
                off = int(off, 0)
                width = 4 if fk == "b32" else 8
                if fk not in ("ptr", "u64", "b32") or off % width or off + width > n:
                    raise SpecError(f"bytes field {t!r}")
                fields.append((fk, spec.buf_index(v) if fk == "ptr" else _int(v, 8 * width), off))
            spec.params.append(Param("bytes", n, fields))
        else:
            raise SpecError(f"lhl-param {kind!r}")
    return spec


def param_bytes(p: Param, addrs: list[int]) -> bytes:
    """A parameter's bytes, given the buffers' addresses."""
    if p.kind == "buf":
        return addrs[p.value].to_bytes(8, "little")
    if p.kind == "b32":
        return p.value.to_bytes(4, "little")
    if p.kind == "u64":
        return p.value.to_bytes(8, "little")
    out = bytearray(p.value)
    for fk, v, off in p.fields:
        width = 4 if fk == "b32" else 8
        out[off:off + width] = (addrs[v] if fk == "ptr" else v).to_bytes(width, "little")
    return bytes(out)


def render(spec: Spec, words_per_buf: list[list[int]]) -> str:
    return "OK " + " ".join(f"{b.name}=[{','.join(str(w) for w in ws)}]"
                            for b, ws in zip(spec.bufs, words_per_buf))


def _norm_word(fmt: str, w: int) -> int:
    def bf16(h: int) -> int:
        return 0x7FFF if h & 0x7F80 == 0x7F80 and h & 0x7F else h
    if fmt == "f32":
        return 0x7FFFFFFF if w & 0x7F800000 == 0x7F800000 and w & 0x7FFFFF else w
    if fmt == "bf16x2":
        return (bf16(w >> 16) << 16) | bf16(w & 0xFFFF)
    return w


def normalize(spec: Spec, outcome: str) -> str:
    """`outcome` with every NaN in an `f32` or `bf16x2` word replaced by the canonical NaN, as
    the Lean harness renders its own (`Harness.Ptx.specOutcome`)."""
    if not outcome.startswith("OK "):
        return outcome
    out = []
    for b, tok in zip(spec.bufs, outcome[3:].split(" ")):
        name, _, ws = tok.partition("=")
        if name != b.name:
            raise SpecError(f"outcome buffer {name!r}, expected {b.name!r}")
        words = [int(w) for w in ws.strip("[]").split(",")] if ws.strip("[]") else []
        out.append(f"{name}=[{','.join(str(_norm_word(f, w)) for f, w in zip(b.fmts, words))}]")
    return "OK " + " ".join(out)
