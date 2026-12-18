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

"""Mutants of the PTX slice for `Conformance/mutate.py`: each is a deliberate bug in the
interpreter, the value operations or the frontend, as (id, file relative to the repository,
old text, new text); `old` must occur exactly once in the file. Every rule the unit tests
(`Languages/Ptx/Tests`) exercise gets at least one, killed by a failing test; every frontend
check a rejection program exercises, and every translation a handwritten program exercises,
gets at least one, killed by the rejection corpus or by a changed outcome."""

I = "Languages/Ptx/Semantics/Interp.lean"
V = "Languages/Ptx/Semantics/Value.lean"
F = "Languages/Ptx/Frontend/ptx2lhl.py"

# (id, file, old, new)
MUTANTS: list[tuple[str, str, str, str]] = [
    # integer operations
    ("mulhi-u64-shift", I, "(a.toNat * b.toNat / 2 ^ 64).toUInt64", "(a.toNat * b.toNat / 2 ^ 63).toUInt64"),
    ("max-s64-unsigned", I, "if a.toInt64 ≥ b.toInt64 then a else b", "if a ≥ b then a else b"),
    ("shl64-no-clamp", I, "| .shl, a, b => if b ≥ 64 then 0 else a <<< b", "| .shl, a, b => a <<< b"),
    ("shl32-no-clamp", I, "| .shl, a, b => if b ≥ 32 then 0 else a <<< b", "| .shl, a, b => a <<< b"),
    ("setp-int-unsigned", I,
     "if signed then (a.toInt64.toInt, b.toInt64.toInt) else (a.toNat, b.toNat)", "(a.toNat, b.toNat)"),
    ("mul-wide-truncates", I, "setReg d (.b64 ((← b32 a).toUInt64 * (← b32 b).toUInt64))",
     "setReg d (.b64 ((← b32 a) * (← b32 b)).toUInt64)"),
    # control flow and the launch
    ("bra-ignores-negation", I, "| some (p, neg) => do pure ((← predReg p) != neg)",
     "| some (p, _) => do pure (← predReg p)"),
    ("end-of-body-returns", I,
     "| none => throw (.stuck s!\"control reaches the end of the body at {pc} without ret\")",
     "| none => pure ()"),
    ("sreg-tid-is-ctaid", I, "| .tidX, e => e.tid", "| .tidX, e => e.ctaid"),
    ("conflict-needs-two-writes", I, "(a.write || b.write) && a.overlaps b",
     "(a.write && b.write) && a.overlaps b"),
    ("no-conflict-check", I, "if conflict logs then", "if false then"),
    ("no-reqntid-check", I, "else if k.reqntid.any (· != L.block) then", "else if false then"),
    ("no-param-size-check", I, "if k.params.map ParamTy.size != L.params.map List.length then",
     "if false then"),
    # memory
    ("load-alignment-unchecked", I,
     "if a % len != 0 then throw (.ub s!\"{len}-byte load at {a}: misaligned\")",
     "if false then throw (.ub s!\"{len}-byte load at {a}: misaligned\")"),
    ("store-alignment-unchecked", I,
     "if a % len != 0 then throw (.ub s!\"{len}-byte store at {a}: misaligned\")",
     "if false then throw (.ub s!\"{len}-byte store at {a}: misaligned\")"),
    ("bounds-ignore-length", I, "a.base.toNat ≤ addr && addr + len ≤ a.base.toNat + a.bytes.size",
     "a.base.toNat ≤ addr && addr ≤ a.base.toNat + a.bytes.size"),
    ("big-endian-read", I, "| b :: bs => b.toNat + 256 * natOfBytes bs",
     "| b :: bs => b.toNat * 256 ^ bs.length + natOfBytes bs"),
    # contraction
    ("no-contraction", I, "let alts := plain :: left.toList ++ right.toList", "let alts := [plain]"),
    ("choice-ignores-oracle", I, "pure (env.oracle s.tick % n)", "pure 0"),
    ("rn-mul-fusable", I, "unless rn do setProd d (x, y)", "setProd d (x, y)"),
    ("neg-keeps-product-sign", I, "if let some (p, q) := pr then setProd d (F32.neg (n \"neg.f32\" [p]) p, q)",
     "if let some (p, q) := pr then setProd d (p, q)"),
    ("mov-drops-product", I, "    setReg d v\n    if let some ab := pr then setProd d ab\n",
     "    setReg d v\n"),
    ("write-keeps-product", I,
     "prods := if r < s.prods.size then s.prods.set! r none else s.prods", "prods := s.prods"),
    # f32 and bf16
    ("fma-rounds-twice", V, "canon q (ExecFloat.fma (ofBits a) (ofBits b) (ofBits c))",
     "canon q (ofBits a * ofBits b + ofBits c)"),
    ("fma-rm-toward-zero", V, "(rounding := .towardNegativeInfinity))", "(rounding := .towardZero))"),
    ("rcp-inverted", V, "canon q (ofBits 0x3F800000 / ofBits a)", "canon q (ofBits a / ofBits 0x3F800000)"),
    # NaN results: the chosen NaN (`Env.nan`), the canonical NaN when the choice is not a NaN
    ("nan-result-not-replaced", V, "if isNaN w then nanOr q else w", "w"),
    ("nan-ignores-choice", V, "def nanOr (q : UInt32) : UInt32 := if isNaN q then q else canonicalNaN",
     "def nanOr (q : UInt32) : UInt32 := canonicalNaN"),
    ("nan-choice-unchecked", V, "def nanOr (q : UInt32) : UInt32 := if isNaN q then q else canonicalNaN",
     "def nanOr (q : UInt32) : UInt32 := q"),
    ("neg-nan-flips-sign", V, "def neg (q a : UInt32) : UInt32 := if isNaN a then nanOr q else a ^^^ 0x80000000",
     "def neg (q a : UInt32) : UInt32 := a ^^^ 0x80000000"),
    ("nan-key-drops-operands", I, '((← read).nan "add.rn.f32" [x, y])', '((← read).nan "add.rn.f32" [])'),
    ("nan-key-mul-rn", I, '(if rn then "mul.rn.f32" else "mul.f32")', '(if rn then "mul.rn.f32" else "mul.rn.f32")'),
    ("bf16-nan-low-half", V, "def ofQ (q : UInt32) : UInt16 := (q >>> 16).toUInt16",
     "def ofQ (q : UInt32) : UInt16 := q.toUInt16"),
    ("bf16-widen-nan-passes", V,
     "def toF32 (q : UInt32) (a : UInt16) : UInt32 := if isNaN a then F32.nanOr q else bits32 a",
     "def toF32 (q : UInt32) (a : UInt16) : UInt32 := bits32 a"),
    ("bf16-abs-nan-clears-sign", V, "def abs (q a : UInt16) : UInt16 := if isNaN a then nanOr q else a &&& 0x7FFF",
     "def abs (q a : UInt16) : UInt16 := a &&& 0x7FFF"),
    ("sat-nan-passes", V, "if isNaN a || holds .lessEqual a 0 then 0", "if holds .lessEqual a 0 then 0"),
    ("setp-ne-unordered", I, "| .ne, a, b => F32.holds .less a b || F32.holds .greater a b",
     "| .ne, a, b => !F32.holds .equal a b"),
    ("selp-swapped", I, "setReg d (.b32 (if ← predReg p then x else y))",
     "setReg d (.b32 (if ← predReg p then y else x))"),
    ("ex2-identity", I, "setReg d (.b32 ((← read).ex2 (← b32 a)))", "setReg d (.b32 (← b32 a))"),
    ("bf16-widen-shift", V, "def bits32 (a : UInt16) : UInt32 := a.toUInt32 <<< 16",
     "def bits32 (a : UInt16) : UInt32 := a.toUInt32 <<< 15"),
    ("bf16-nan-not-replaced", V, "if F32.isNaN a then nanOr q", "if false then nanOr q"),
    ("bf16-abs-keeps-sign", V, "else a &&& 0x7FFF", "else a &&& 0xFFFF"),
    ("bf16x2-halves-swapped", I, "setReg d (.b32 ((hi.toUInt32 <<< 16) ||| lo.toUInt32))",
     "setReg d (.b32 ((lo.toUInt32 <<< 16) ||| hi.toUInt32))"),
    ("unpack-lo-is-hi", I, "setReg lo (.b16 w.toUInt16)", "setReg lo (.b16 (w >>> 16).toUInt16)"),
    # the frontend: checks the rejection programs exercise
    ("fe-register-range", F, "if int(m.group(2)) >= count or (", "if ("),
    ("fe-register-type", F, "        if fty != ty:\n", "        if False:\n"),
    ("fe-ld-v4-offset", F, """        if off:
            reject(f"{op} with an offset", line)
        return f".ldGlobalV4""", """        return f".ldGlobalV4"""),
    ("fe-ex2-without-ftz", F, '"ex2.approx.ftz.f32": "fex2"}',
     '"ex2.approx.ftz.f32": "fex2", "ex2.approx.f32": "fex2"}'),
    ("fe-rcp-approx", F, '"rcp.rn.f32": "frcp"', '"rcp.rn.f32": "frcp", "rcp.approx.f32": "frcp"'),
    ("fe-predicated-instr", F, """        if guard:
            reject(f"predicated {op}", line)
""", ""),
    ("fe-target", F, 'm.groups() != ("8.8", "sm_103a", "64")', 'm.groups()[0] != "8.8"'),
    # the frontend: translations the handwritten programs exercise
    ("fe-sreg-tid-is-ctaid", F, '"%tid.x": "tidX"', '"%tid.x": "ctaidX"'),
    ("fe-fma-rm-as-rn", F, 'name = "ffma" if op == "fma.rn.f32" else "ffmaRm"', 'name = "ffma"'),
    ("fe-selp-swapped", F, '{o.r32(ops[1], f32)} {o.r32(ops[2], f32)} "',
     '{o.r32(ops[2], f32)} {o.r32(ops[1], f32)} "'),
    ("fe-bf16x2-swapped", F, '.cvtBf16x2 {o.reg(ops[0], \'b32\')} {o.r32(ops[1], True)} {o.r32(ops[2], True)}',
     '.cvtBf16x2 {o.reg(ops[0], \'b32\')} {o.r32(ops[2], True)} {o.r32(ops[1], True)}'),
    ("fe-unpack-swapped", F, "return f\".unpack {o.reg(lo, 'b16')} {o.reg(hi, 'b16')}",
     "return f\".unpack {o.reg(hi, 'b16')} {o.reg(lo, 'b16')}"),
    ("fe-setp-s64-unsigned", F, '"setp.le.s64": ("le", "true")', '"setp.le.s64": ("le", "false")'),
    ("fe-branch-negation", F, "{'true' if neg else 'false'}", "{'false'}"),
    ("fe-st-offset-dropped", F, 'return f".stGlobal {r} ({off})', 'return f".stGlobal {r} (0)'),
    ("fe-label-off-by-one", F, 'labels[lab] = sum(1 for it in items if it[1] == "instr")',
     'labels[lab] = sum(1 for it in items if it[1] == "instr") + 1'),
    ("fe-rn-dropped", F, 'rn = "true" if m.group(2) else "false"', 'rn = "false"'),
    # scalar integer and memory forms
    ("xor64-is-or", I, "  | .xor, a, b => a ^^^ b\n\ndef iop32", "  | .xor, a, b => a ||| b\n\ndef iop32"),
    ("xor32-is-or", I, "  | .xor, a, b => a ^^^ b\n\n/-- `a + b`", "  | .xor, a, b => a ||| b\n\n/-- `a + b`"),
    ("madlo32-subtracts", I, ".w32 => setReg d (.b32 ((← b32 a) * (← b32 b) + (← b32 c)))",
     ".w32 => setReg d (.b32 ((← b32 a) * (← b32 b) - (← b32 c)))"),
    ("madlo64-drops-addend", I, "(← b64 a) * (← b64 b) + (← b64 c)", "(← b64 a) * (← b64 b)"),
    ("pack-swapped", I, "(h.toUInt32 <<< 16) ||| l.toUInt32", "(l.toUInt32 <<< 16) ||| h.toUInt32"),
    ("unpack64-hi-shift", I, "setReg r (.b32 (w >>> 32).toUInt32)", "setReg r (.b32 (w >>> 16).toUInt32)"),
    ("ld16-big-endian", I, "if len == 2 then setReg d (.b16 n.toUInt16)",
     "if len == 2 then setReg d (.b16 (n / 256 + n % 256 * 256).toUInt16)"),
    ("ld64-low-word", I, "else if len == 8 then setReg d (.b64 n.toUInt64)",
     "else if len == 8 then setReg d (.b64 (n % 2 ^ 32).toUInt64)"),
    ("st16-four-bytes", I, "(bytesOfNat (← b16 v).toNat 2)", "(bytesOfNat (← b16 v).toNat 4)"),
    ("selp16-swapped", I, "setReg d (.b16 (if ← predReg p then x else y))",
     "setReg d (.b16 (if ← predReg p then y else x))"),
    # abs.f32, setp.nan.f32, cvt.rn.bf16.f32, cvt.rs.satfinite.bf16x2.f32
    ("abs-keeps-sign", V, "else 0x7FFFFFFF &&& a", "else a"),
    ("abs-nan-clears-sign", V, "if isNaN a then nanOr q else 0x7FFFFFFF &&& a",
     "if false then nanOr q else 0x7FFFFFFF &&& a"),
    ("setp-nan-both", I, "(F32.isNaN x || F32.isNaN y)", "(F32.isNaN x && F32.isNaN y)"),
    ("cvt-bf16-truncates", I, "(BF16.ofF32 (BF16.ofQ ((← read).nan \"cvt.rn.bf16.f32\" [x])) x)",
     "(BF16.ofF32Rs (BF16.ofQ ((← read).nan \"cvt.rn.bf16.f32\" [x])) 0 x)"),
    ("rs-carry-strict", V, "+ r.toUInt32 ≥ 0x10000", "+ r.toUInt32 > 0x10000"),
    ("rs-satfinite-to-inf", V, "then (sign ||| 0x7F7F).toUInt16", "then (sign ||| 0x7F80).toUInt16"),
    ("rs-satfinite-misses-inf", V, "if mag > 0x7F7F0000 then", "if mag > 0x7F800000 then"),
    ("rs-sign-dropped", V, "(sign ||| (if up then t + 1 else t)).toUInt16", "((if up then t + 1 else t)).toUInt16"),
    ("rs-nan-saturates", V, "if (F32.isNaN a) then nanOr q", "if false then nanOr q"),
    ("rs-random-halves-swapped", I, "(bits >>> 16).toUInt16 x", "bits.toUInt16 x"),
    ("rs-halves-swapped", I, "setReg d (.b32 (hi.toUInt32 <<< 16 ||| lo.toUInt32))",
     "setReg d (.b32 (lo.toUInt32 <<< 16 ||| hi.toUInt32))"),
    # the frontend: checks the rejection programs exercise
    ("fe-unpack64-both-sinks", F, 'if lo == hi == "_":', 'if False:'),
    ("fe-sink-uniqueness", F, 'named = [p for p in parts if p != "_"]', 'named = [p for p in parts if False]'),
    ("fe-ld-offset", F, """        if off:
            reject(f"{op} with an offset", line)
        return f".ldGlobal {width}""", """        return f".ldGlobal {width}"""),
    ("fe-st16-offset", F, """        if off:
            reject(f"{op} with an offset", line)
        return f".stGlobal16""", """        return f".stGlobal16"""),
    ("fe-bra-uni-guarded", F, 'if op == "bra.uni" and guard:', 'if False:'),
    ("fe-rbits-immediate", F, 'if not ops[3].startswith("%"):', 'if False:'),
    # the frontend: translations the handwritten programs exercise
    ("fe-xor32-as-or", F, '"xor.b32": "xor"', '"xor.b32": "or"'),
    ("fe-add32-as-sub", F, '"add.s32": "add"', '"add.s32": "sub"'),
    ("fe-and64-as-or", F, '"and.b64": "and"', '"and.b64": "or"'),
    ("fe-setp-ge-as-le", F, '"setp.ge.u64": ("ge", "false")', '"setp.ge.u64": ("le", "false")'),
    ("fe-setp-ne-as-eq", F, '"setp.ne.b64": ("ne", "false")', '"setp.ne.b64": ("eq", "false")'),
    ("fe-mad64-addend", F, "f\"{o.r64(ops[3])}\")", "f\"{o.r64(ops[1])}\")"),
    ("fe-pack-swapped", F, "return f\".pack {o.reg(ops[0], 'b32')} {o.reg(lo, 'b16')} {o.reg(hi, 'b16')}\"",
     "return f\".pack {o.reg(ops[0], 'b32')} {o.reg(hi, 'b16')} {o.reg(lo, 'b16')}\""),
    ("fe-unpack64-swapped", F, 'return f".unpack64 {ds[0]} {ds[1]}', 'return f".unpack64 {ds[1]} {ds[0]}'),
    ("fe-ld32-as-ld64", F, '"ld.global.b32": (4, "b32")', '"ld.global.b32": (8, "b32")'),
    ("fe-selp16-swapped", F, "f\".selp16 {o.reg(ops[0], 'b16')} {o.reg(ops[1], 'b16')} {o.reg(ops[2], 'b16')} \"",
     "f\".selp16 {o.reg(ops[0], 'b16')} {o.reg(ops[2], 'b16')} {o.reg(ops[1], 'b16')} \""),
    ("fe-abs-as-neg", F, '"abs.f32": "fabs"', '"abs.f32": "fneg"'),
    ("fe-cvt-rs-swapped", F, "f\"{o.r32(ops[2], True)} (.reg {o.reg(ops[3], 'b32')})\")",
     "f\"{o.r32(ops[1], True)} (.reg {o.reg(ops[3], 'b32')})\")"),
    ("fe-bra-uni-falls-through", F, 'if op in ("bra", "bra.uni"):', 'if op == "bra":'),
]
