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

"""Translate a PTX module into the PTX slice's syntax (`Semantics/Syntax.lean`,
namespace `Ptx`), run by `Semantics/Interp.lean`.

    ptx2lhl.py --src FILE.ptx --module NS > out.lean     exit 0 a translation, 3 a rejection

The slice is classified in `FEATURES.md`; anything else is `REJECT <reason> (<construct>,
line N)` on stderr and exit 3 (fail-closed). A failure of the frontend itself is a Python
error (exit 1), never 3.

The module (comments `//` and `/* */` removed first; ASCII only):

- `.version 8.8`, `.target sm_103a`, `.address_size 64`, in that order, then exactly one
  `[.visible] .entry NAME ( params ) [.reqntid X, 1, 1] { body }`;
- parameters: `.param .u64 N`, `.param .b32 N`, `.param .align A .b8 N[S]`;
- the body: `.reg .{pred,b16,b32,b64} %NAME<K>;` declarations, labels `$NAME:` and the
  instructions of `FEATURES.md`, each `[@[!]%p] opcode operands;`, with predication only
  on `bra` (not on `bra.uni`).

Every register operand must be declared, with the type the instruction needs; every
immediate must fit its operand's width; every branch target must be a label of the body;
a `ld.param` must lie inside its parameter. Registers are numbered in order of first
mention, labels become instruction indices. Standard library only.
"""

from __future__ import annotations

import argparse
import os
import re
import sys

MAX_BYTES = 1 << 22


class Reject(Exception):
    pass


def reject(msg: str, line: int | None = None):
    raise Reject(msg if line is None else f"{msg} (line {line})")


# --- text -----------------------------------------------------------------------------


def strip_comments(text: str) -> str:
    """Remove comments, keeping newlines so that line numbers stay right."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("//", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/*", i):
            j = text.find("*/", i + 2)
            if j < 0:
                reject("unterminated comment")
            out.append("\n" * text.count("\n", i, j))
            i = j + 2
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def body_statements(text: str, line0: int):
    """Split a kernel body into `(line, statement)`: instructions and declarations end at
    `;`, labels `$NAME:` stand alone. Braces appear only inside vector operands."""
    out, buf, line, start, depth = [], [], line0, line0, 0
    for ch in text:
        if ch == "\n":
            line += 1
        if not buf and ch.isspace():
            continue
        if not buf:
            start = line
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                reject("unbalanced '}' in the body", line)
        if ch == ";" and depth == 0:
            out.append((start, "".join(buf).strip()))
            buf = []
            continue
        buf.append(ch)
        m = re.fullmatch(r"(\$[A-Za-z_][\w$]*)\s*:", "".join(buf))
        if m and depth == 0:
            out.append((start, m.group(1) + ":"))
            buf = []
    if "".join(buf).strip() or depth:
        reject("statement without ';' at the end of the body", line)
    return out


def split_operands(s: str) -> list[str]:
    """Split at top-level commas (not inside `{}` or `[]`)."""
    out, buf, depth = [], [], 0
    for ch in s:
        if ch in "{[":
            depth += 1
        elif ch in "}]":
            depth -= 1
        if ch == "," and depth == 0:
            out.append("".join(buf).strip())
            buf = []
        else:
            buf.append(ch)
    if "".join(buf).strip():
        out.append("".join(buf).strip())
    return out


# --- registers and operands -----------------------------------------------------------

REG_TYPES = {"pred", "b16", "b32", "b64"}
SREGS = {"%tid.x": "tidX", "%ntid.x": "ntidX", "%ctaid.x": "ctaidX", "%nctaid.x": "nctaidX"}


class Regs:
    def __init__(self):
        self.families: dict[str, tuple[str, int]] = {}
        self.ids: dict[str, int] = {}

    def declare(self, ty: str, name: str, count: int, line: int):
        if ty not in REG_TYPES:
            reject(f"register type .{ty}", line)
        if not re.fullmatch(r"%[A-Za-z_]\w*", name) or name in self.families:
            reject(f"register family {name}", line)
        if not 1 <= count <= 1 << 16:
            reject(f"register family {name}<{count}>", line)
        self.families[name] = (ty, count)

    def reg(self, tok: str, ty: str, line: int) -> int:
        m = re.fullmatch(r"(%[A-Za-z_]+)(\d+)", tok)
        if not m or m.group(1) not in self.families:
            reject(f"undeclared register {tok}", line)
        fty, count = self.families[m.group(1)]
        if int(m.group(2)) >= count or (m.group(2) != "0" and m.group(2).startswith("0")):
            reject(f"register {tok} outside {m.group(1)}<{count}>", line)
        if fty != ty:
            reject(f"register {tok} is .{fty}, the instruction needs .{ty}", line)
        return self.ids.setdefault(tok, len(self.ids))


def parse_int(tok: str, bits: int, line: int) -> int:
    """An integer immediate that fits `bits` bits, signed or unsigned; two's complement."""
    if re.fullmatch(r"-?0[xX][0-9a-fA-F]+", tok):
        v = int(tok, 16)
    elif re.fullmatch(r"-?(0|[1-9]\d*)", tok):
        v = int(tok)
    else:
        reject(f"immediate {tok!r}", line)
    if not -(1 << (bits - 1)) <= v < (1 << bits):
        reject(f"immediate {tok} does not fit {bits} bits", line)
    return v % (1 << bits)


def parse_f32(tok: str, line: int) -> int:
    m = re.fullmatch(r"0[fF]([0-9a-fA-F]{8})", tok)
    if not m:
        reject(f"f32 immediate {tok!r} (only 0fXXXXXXXX)", line)
    return int(m.group(1), 16)


class Operands:
    def __init__(self, regs: Regs, line: int):
        self.regs, self.line = regs, line

    def reg(self, tok, ty):
        return self.regs.reg(tok, ty, self.line)

    def r32(self, tok, f32=False):
        """A 32-bit operand: a `.b32` register or an immediate."""
        if tok.startswith("%"):
            return f"(.reg {self.reg(tok, 'b32')})"
        v = parse_f32(tok, self.line) if f32 else parse_int(tok, 32, self.line)
        return f"(.imm32 {v:#x})"

    def r64(self, tok):
        if tok.startswith("%"):
            return f"(.reg {self.reg(tok, 'b64')})"
        return f"(.imm64 {parse_int(tok, 64, self.line):#x})"

    def addr(self, tok):
        """`[%r]` or `[%r+off]`: the register and the offset."""
        m = re.fullmatch(r"\[\s*(%\w+)\s*(?:\+\s*(-?\w+)\s*)?\]", tok)
        if not m:
            reject(f"address operand {tok!r}", self.line)
        off = int(m.group(2), 0) if m.group(2) else 0
        return self.reg(m.group(1), "b64"), off

    def vec(self, tok, n=4, dest=False):
        m = re.fullmatch(r"\{(.*)\}", tok.strip())
        parts = [p.strip() for p in m.group(1).split(",")] if m else []
        if len(parts) != n:
            reject(f"vector operand {tok!r} (expected {n} elements)", self.line)
        # the PTX ISA, "Vectors as Operands": a destination vector's elements must be
        # unique, otherwise the behavior is undefined
        named = [p for p in parts if p != "_"]  # `_`: the sink, where allowed
        if dest and len(set(named)) != len(named):
            reject(f"vector destination {tok!r} with a repeated element", self.line)
        return parts


# --- instructions ---------------------------------------------------------------------

F32_CMP = {"eq", "ne", "lt", "le", "gt", "ge"}
IBIN64 = {"add.s64": "add", "sub.s64": "sub", "mul.lo.s64": "mulLo", "mul.hi.u64": "mulHiU",
          "max.s64": "maxS", "shl.b64": "shl", "shr.u64": "shrU", "and.b64": "and",
          "or.b64": "or", "xor.b64": "xor"}
IBIN32 = {"add.s32": "add", "mul.lo.s32": "mulLo", "max.s32": "maxS", "shl.b32": "shl",
          "shr.u32": "shrU", "and.b32": "and", "or.b32": "or", "xor.b32": "xor"}
SETP_I = {"setp.le.u64": ("le", "false"), "setp.lt.u64": ("lt", "false"),
          "setp.ge.u64": ("ge", "false"), "setp.le.s64": ("le", "true"),
          "setp.eq.b64": ("eq", "false"), "setp.ne.b64": ("ne", "false")}
LD_GLOBAL = {"ld.global.b16": (2, "b16"), "ld.global.b32": (4, "b32"), "ld.global.b64": (8, "b64")}


def arity(ops, n, op, line):
    if len(ops) != n:
        reject(f"{op}: {len(ops)} operands, expected {n}", line)


def translate_instr(op: str, ops: list[str], o: Operands, params, line: int) -> str:
    """One instruction (without predication or branches) as a Lean `Instr`."""
    if op.startswith("ld.param."):
        ty = op[len("ld.param."):]
        width = {"b64": 8, "u64": 8, "b32": 4, "u32": 4, "s32": 4, "f32": 4}.get(ty)
        if width is None:
            reject(f"instruction {op}", line)
        arity(ops, 2, op, line)
        d = o.reg(ops[0], "b64" if width == 8 else "b32")
        m = re.fullmatch(r"\[\s*([A-Za-z_][\w$]*)\s*(?:\+\s*(\d+)\s*)?\]", ops[1])
        if not m or m.group(1) not in params:
            reject(f"ld.param operand {ops[1]!r}", line)
        idx, kind, size, align = params[m.group(1)]
        off = int(m.group(2) or 0)
        if kind == "bytes":
            if off + width > size or off % width or align % width:
                reject(f"ld.param of {width} bytes at {off} in {m.group(1)}[{size}] .align {align}", line)
        elif off != 0 or width != size:
            reject(f"ld.param of {width} bytes from a {size}-byte scalar parameter", line)
        return f".ldParam {d} {idx} {off} {width}"
    if op == "cvta.to.global.u64":
        arity(ops, 2, op, line)
        return f".cvtaGlobal {o.reg(ops[0], 'b64')} {o.reg(ops[1], 'b64')}"
    if op == "mov.b32" and ops and ops[0].startswith("{"):
        arity(ops, 2, op, line)
        lo, hi = o.vec(ops[0], 2, dest=True)
        return f".unpack {o.reg(lo, 'b16')} {o.reg(hi, 'b16')} {o.reg(ops[1], 'b32')}"
    if op == "mov.b32" and len(ops) == 2 and ops[1].startswith("{"):
        lo, hi = o.vec(ops[1], 2)
        return f".pack {o.reg(ops[0], 'b32')} {o.reg(lo, 'b16')} {o.reg(hi, 'b16')}"
    if op == "mov.b64" and ops and ops[0].startswith("{"):
        arity(ops, 2, op, line)
        lo, hi = o.vec(ops[0], 2, dest=True)
        if lo == hi == "_":
            reject(f"{op}: both destinations are '_'", line)
        ds = ["none" if t == "_" else f"(some {o.reg(t, 'b32')})" for t in (lo, hi)]
        return f".unpack64 {ds[0]} {ds[1]} {o.reg(ops[1], 'b64')}"
    if op in ("mov.u32", "mov.b32", "mov.f32", "mov.b16", "mov.b64", "mov.u64"):
        arity(ops, 2, op, line)
        ty = {"b16": "b16", "b64": "b64", "u64": "b64"}.get(op[4:], "b32")
        d = o.reg(ops[0], ty)
        src = ops[1]
        if src in SREGS:
            if op != "mov.u32":
                reject(f"{op} from a special register", line)
            return f".movSreg {d} .{SREGS[src]}"
        if src.startswith("%"):
            return f".mov {d} {o.reg(src, ty)}"
        if ty == "b16":
            return f".movImm {d} (.b16 {parse_int(src, 16, line):#x})"
        if ty == "b64":
            return f".movImm {d} (.b64 {parse_int(src, 64, line):#x})"
        v = parse_f32(src, line) if op == "mov.f32" or src[:2] in ("0f", "0F") else parse_int(src, 32, line)
        return f".movImm {d} (.b32 {v:#x})"
    if op in IBIN64:
        arity(ops, 3, op, line)
        b = o.r32(ops[2]) if IBIN64[op] in ("shl", "shrU") else o.r64(ops[2])
        return f".ibin .{IBIN64[op]} .w64 {o.reg(ops[0], 'b64')} {o.r64(ops[1])} {b}"
    if op in IBIN32:
        arity(ops, 3, op, line)
        return f".ibin .{IBIN32[op]} .w32 {o.reg(ops[0], 'b32')} {o.r32(ops[1])} {o.r32(ops[2])}"
    if op in ("mad.lo.s32", "mad.lo.s64"):
        arity(ops, 4, op, line)
        if op.endswith("64"):
            return (f".madLo .w64 {o.reg(ops[0], 'b64')} {o.r64(ops[1])} {o.r64(ops[2])} "
                    f"{o.r64(ops[3])}")
        return f".madLo .w32 {o.reg(ops[0], 'b32')} {o.r32(ops[1])} {o.r32(ops[2])} {o.r32(ops[3])}"
    if op == "mul.wide.u32":
        arity(ops, 3, op, line)
        return f".mulWideU32 {o.reg(ops[0], 'b64')} {o.r32(ops[1])} {o.r32(ops[2])}"
    if op == "cvt.u64.u32":
        arity(ops, 2, op, line)
        return f".cvtU64U32 {o.reg(ops[0], 'b64')} {o.r32(ops[1])}"
    if op == "cvt.u32.u64":
        arity(ops, 2, op, line)
        return f".cvtU32U64 {o.reg(ops[0], 'b32')} {o.r64(ops[1])}"
    if op in SETP_I:
        arity(ops, 3, op, line)
        c, signed = SETP_I[op]
        return f".setpI .{c} {signed} {o.reg(ops[0], 'pred')} {o.r64(ops[1])} {o.r64(ops[2])}"
    if op == "ld.global.v4.b32":
        arity(ops, 2, op, line)
        ds = [o.reg(t, "b32") for t in o.vec(ops[0], dest=True)]
        r, off = o.addr(ops[1])
        if off:
            reject(f"{op} with an offset", line)
        return f".ldGlobalV4 {ds[0]} {ds[1]} {ds[2]} {ds[3]} {r}"
    if op == "st.global.v4.b32":
        arity(ops, 2, op, line)
        r, off = o.addr(ops[0])
        if off:
            reject(f"{op} with an offset", line)
        vs = [o.r32(t) for t in o.vec(ops[1])]
        return f".stGlobalV4 {r} {' '.join(vs)}"
    if op in LD_GLOBAL:
        arity(ops, 2, op, line)
        width, ty = LD_GLOBAL[op]
        d = o.reg(ops[0], ty)
        r, off = o.addr(ops[1])
        if off:
            reject(f"{op} with an offset", line)
        return f".ldGlobal {width} {d} {r}"
    if op == "st.global.b16":
        arity(ops, 2, op, line)
        r, off = o.addr(ops[0])
        if off:
            reject(f"{op} with an offset", line)
        return f".stGlobal16 {r} {o.reg(ops[1], 'b16')}"
    if op in ("st.global.b32", "st.global.u32", "st.global.s32", "st.global.f32"):
        arity(ops, 2, op, line)
        r, off = o.addr(ops[0])
        return f".stGlobal {r} ({off}) {o.r32(ops[1], f32=op.endswith('f32'))}"
    m = re.fullmatch(r"(add|sub|mul)(\.rn)?\.f32", op)
    if m:
        arity(ops, 3, op, line)
        name = {"add": "fadd", "sub": "fsub", "mul": "fmul"}[m.group(1)]
        rn = "true" if m.group(2) else "false"
        return f".{name} {rn} {o.reg(ops[0], 'b32')} {o.r32(ops[1], True)} {o.r32(ops[2], True)}"
    if op in ("fma.rn.f32", "fma.rm.f32"):
        arity(ops, 4, op, line)
        name = "ffma" if op == "fma.rn.f32" else "ffmaRm"
        return (f".{name} {o.reg(ops[0], 'b32')} {o.r32(ops[1], True)} "
                f"{o.r32(ops[2], True)} {o.r32(ops[3], True)}")
    unary = {"neg.f32": "fneg", "abs.f32": "fabs", "rcp.rn.f32": "frcp", "cvt.sat.f32.f32": "fsat",
             "ex2.approx.ftz.f32": "fex2"}
    if op in unary:
        arity(ops, 2, op, line)
        return f".{unary[op]} {o.reg(ops[0], 'b32')} {o.r32(ops[1], True)}"
    m = re.fullmatch(r"setp\.(\w+)\.f32", op)
    if m and m.group(1) in F32_CMP:
        arity(ops, 3, op, line)
        return f".setp .{m.group(1)} {o.reg(ops[0], 'pred')} {o.r32(ops[1], True)} {o.r32(ops[2], True)}"
    if op == "setp.nan.f32":
        arity(ops, 3, op, line)
        return f".setpNan {o.reg(ops[0], 'pred')} {o.r32(ops[1], True)} {o.r32(ops[2], True)}"
    if op == "selp.b16":
        arity(ops, 4, op, line)
        return (f".selp16 {o.reg(ops[0], 'b16')} {o.reg(ops[1], 'b16')} {o.reg(ops[2], 'b16')} "
                f"{o.reg(ops[3], 'pred')}")
    if op in ("selp.f32", "selp.b32", "selp.u32", "selp.s32"):
        arity(ops, 4, op, line)
        f32 = op == "selp.f32"
        return (f".selp {o.reg(ops[0], 'b32')} {o.r32(ops[1], f32)} {o.r32(ops[2], f32)} "
                f"{o.reg(ops[3], 'pred')}")
    if op == "cvt.f32.bf16":
        arity(ops, 2, op, line)
        return f".cvtF32Bf16 {o.reg(ops[0], 'b32')} {o.reg(ops[1], 'b16')}"
    if op == "cvt.rn.bf16x2.f32":
        arity(ops, 3, op, line)
        return f".cvtBf16x2 {o.reg(ops[0], 'b32')} {o.r32(ops[1], True)} {o.r32(ops[2], True)}"
    if op == "cvt.rn.bf16.f32":
        arity(ops, 2, op, line)
        return f".cvtBf16 {o.reg(ops[0], 'b16')} {o.r32(ops[1], True)}"
    if op == "cvt.rs.satfinite.bf16x2.f32":
        arity(ops, 4, op, line)
        # `rbits` is a `.b32` register operand (the PTX ISA, "cvt")
        if not ops[3].startswith("%"):
            reject(f"{op}: rbits {ops[3]!r} is not a register", line)
        return (f".cvtRsBf16x2 {o.reg(ops[0], 'b32')} {o.r32(ops[1], True)} "
                f"{o.r32(ops[2], True)} (.reg {o.reg(ops[3], 'b32')})")
    if op == "setp.gt.bf16":
        arity(ops, 3, op, line)
        return f".setpBf16 .gt {o.reg(ops[0], 'pred')} {o.reg(ops[1], 'b16')} {o.reg(ops[2], 'b16')}"
    if op == "abs.bf16":
        arity(ops, 2, op, line)
        return f".absBf16 {o.reg(ops[0], 'b16')} {o.reg(ops[1], 'b16')}"
    reject(f"instruction {op}", line)


# --- the module -----------------------------------------------------------------------


def parse_params(text: str, line: int):
    params, lean = {}, []
    for i, p in enumerate(split_operands(text)):
        m = re.fullmatch(r"\.param\s+\.(u64|b32)\s+([A-Za-z_][\w$]*)", p)
        if m:
            size = 8 if m.group(1) == "u64" else 4
            params[m.group(2)] = (i, m.group(1), size, size)
            lean.append(f".{m.group(1)}")
            continue
        m = re.fullmatch(r"\.param\s+\.align\s+(\d+)\s+\.b8\s+([A-Za-z_][\w$]*)\s*\[\s*(\d+)\s*\]", p)
        if m and int(m.group(1)) in (1, 2, 4, 8, 16) and 0 < int(m.group(3)) <= 4096:
            params[m.group(2)] = (i, "bytes", int(m.group(3)), int(m.group(1)))
            lean.append(f"(.bytes {int(m.group(3))})")
            continue
        reject(f"parameter {p!r}", line)
    if len(params) != len(lean):
        reject("duplicate parameter name", line)
    return params, lean


def translate(src: str, module: str) -> str:
    raw = open(src, "rb").read()
    if len(raw) > MAX_BYTES:
        reject(f"file over {MAX_BYTES} bytes")
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError:
        reject("non-ASCII text")
    text = strip_comments(text)
    m = re.match(r"\s*\.version\s+(\S+)\s+\.target\s+(\S+)\s+\.address_size\s+(\S+)\s", text)
    if not m or m.groups() != ("8.8", "sm_103a", "64"):
        reject("expected `.version 8.8`, `.target sm_103a`, `.address_size 64`", 1)
    pos = m.end()
    m = re.compile(r"\s*(?:\.visible\s+)?\.entry\s+([A-Za-z_][\w$]*)\s*\(([^()]*)\)([^{]*)\{",
                   re.S).match(text, pos)
    if not m:
        reject("expected one kernel: [.visible] .entry NAME (params) [.reqntid X, 1, 1] { body }",
               text.count("\n", 0, pos) + 1)
    hline = text.count("\n", 0, m.start(1)) + 1
    name, ptext, attrs = m.group(1), m.group(2), m.group(3).strip()
    close = text.rfind("}")
    if close < m.end() or text[close + 1:].strip():
        reject("expected the kernel body to end the module", hline)
    params, lean_params = parse_params(ptext, hline)
    reqntid = "none"
    if attrs:
        a = re.fullmatch(r"\.reqntid\s+(\d+)\s*,\s*1\s*,\s*1", attrs)
        if not a or not 1 <= int(a.group(1)) <= 1024:
            reject(f"kernel attribute {attrs!r}", hline)
        reqntid = f"(some {int(a.group(1))})"
    if re.search(r"\.entry\b|\.func\b", text[m.end():close]):
        reject("more than one function in the module", hline)
    body = body_statements(text[m.end():close], text.count("\n", 0, m.end()) + 1)

    regs = Regs()
    labels: dict[str, int] = {}
    items = []  # (line, kind, payload)
    for line, s in body:
        if s.startswith(".reg"):
            d = re.fullmatch(r"\.reg\s+\.(\w+)\s+(%\w+?)<(\d+)>", s)
            if not d:
                reject(f"register declaration {s!r}", line)
            regs.declare(d.group(1), d.group(2), int(d.group(3)), line)
        elif s.endswith(":"):
            lab = s[:-1].strip()
            if lab in labels:
                reject(f"label {lab} defined twice", line)
            labels[lab] = sum(1 for it in items if it[1] == "instr")
        elif s.startswith("."):
            reject(f"directive {s.split()[0]}", line)
        else:
            items.append((line, "instr", s))

    out = []
    for line, _, s in items:
        m = re.fullmatch(r"(@!?%\w+\s+)?([a-z][\w.]*)\s*(.*)", s, re.S)
        if not m:
            reject(f"instruction {s[:40]!r}", line)
        guard, op, ops = (m.group(1) or "").strip(), m.group(2), split_operands(m.group(3))
        o = Operands(regs, line)
        if op == "bra.uni" and guard:
            # `.uni` asserts that the guard is the same in every thread of a warp, which
            # the semantics does not check
            reject(f"predicated {op}", line)
        if op in ("bra", "bra.uni"):
            arity(ops, 1, op, line)
            if ops[0] not in labels:
                reject(f"branch to {ops[0]!r}, not a label of the body", line)
            g = "none"
            if guard:
                neg = guard.startswith("@!")
                g = f"(some ({o.reg(guard.lstrip('@!'), 'pred')}, {'true' if neg else 'false'}))"
            out.append(f".bra {g} {labels[ops[0]]}")
            continue
        if guard:
            reject(f"predicated {op}", line)
        if op == "ret":
            arity(ops, 0, op, line)
            out.append(".ret")
            continue
        out.append(translate_instr(op, ops, o, params, line))

    body_lean = ",\n      ".join(out)
    return (f"import Ptx.Semantics.Interp\n\n"
            f"/-! Generated by `ptx2lhl.py` from `{os.path.basename(src)}`; do not edit. -/\n\n"
            f"set_option maxRecDepth 100000\n\n"
            f"namespace {module}\nopen Ptx\n\n"
            f"def prog : Program := {{ funcs := [{{\n"
            f"  name := \"{name}\",\n"
            f"  params := [{', '.join(lean_params)}],\n"
            f"  reqntid := {reqntid},\n"
            f"  body := [\n      {body_lean}] }}] }}\n\n"
            f"end {module}\n")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--module", required=True)
    a = ap.parse_args()
    if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*(\.[A-Z][A-Za-z0-9_]*)*", a.module):
        ap.error("--module: a Lean namespace")
    try:
        out = translate(a.src, a.module)
    except Reject as e:
        print(f"REJECT {e}", file=sys.stderr)
        sys.exit(3)
    sys.stdout.write(out)


if __name__ == "__main__":
    main()
