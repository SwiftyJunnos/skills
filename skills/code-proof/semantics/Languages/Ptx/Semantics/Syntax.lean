-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

module

public import Ptx.Semantics.Value

/-!
# Syntax of the PTX slice

What `Frontend/ptx2lhl.py` emits from a PTX module (`Frontend/FEATURES.md` classifies
the slice). A kernel (`.entry`) is a `Func`: its parameters, the block shape it requires
(`.reqntid`), and its instructions, in order; branch targets are instruction indices.
Registers are numbered by the frontend, one number per declared register name; the
frontend checks every instruction's operand types against the registers' declared types.

The slice is a data-parallel kernel: 64-bit address arithmetic, a grid-stride loop,
16-byte vector loads and stores of global memory, and `f32`/`bf16` arithmetic, with no
shared memory, barrier or atomic.
-/

@[expose] public section

namespace Ptx

/-- A kernel parameter: a 64-bit or 32-bit scalar, or a by-value byte array. -/
inductive ParamTy where
  | u64
  | b32
  | bytes (n : Nat)
  deriving Repr, DecidableEq, Inhabited

def ParamTy.size : ParamTy → Nat
  | .u64 => 8
  | .b32 => 4
  | .bytes n => n

inductive Operand where
  | reg (r : Nat)
  /-- A 32-bit immediate: an integer, or an `f32` as `0fXXXXXXXX` (its bits). -/
  | imm32 (w : UInt32)
  /-- A 64-bit integer immediate. -/
  | imm64 (w : UInt64)
  deriving Repr, DecidableEq, Inhabited

/-- `setp`'s comparisons; on `f32` and `bf16` all ordered, false when an operand is NaN
(the PTX ISA, "setp", "Floating Point Comparison Operators"). -/
inductive Cmp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq, Inhabited

/-- The special registers of the slice: the `x` coordinates of the launch. -/
inductive Sreg where
  | tidX | ntidX | ctaidX | nctaidX
  deriving Repr, DecidableEq, Inhabited

inductive Width where
  | w32 | w64
  deriving Repr, DecidableEq, Inhabited

/-- Integer operations, wrapping at the width. `mulLo`: the low half of the product;
`mulHiU`: the high half of the unsigned double-width product; `maxS`: signed maximum;
shifts by at least the width give `0`. -/
inductive IOp where
  | add | sub | mulLo | mulHiU | maxS | shl | shrU | and | or | xor
  deriving Repr, DecidableEq, Inhabited

inductive Instr where
  /-- `ld.param.<w> d, [p+off]`: `bytes` (4 or 8) little-endian bytes of parameter `p`. -/
  | ldParam (dst : Nat) (param : Nat) (off : Nat) (bytes : Nat)
  /-- `cvta.to.global.u64 d, a`: the generic address `a` as a global one. -/
  | cvtaGlobal (dst src : Nat)
  /-- `mov.u32 d, %tid.x` and the like. -/
  | movSreg (dst : Nat) (s : Sreg)
  /-- `mov.{b16,b32,u32,b64} d, a` from a register; a fusable product stays fusable. -/
  | mov (dst : Nat) (src : Nat)
  /-- `mov.{b16,b32,u32,f32,b64} d, imm`. -/
  | movImm (dst : Nat) (v : Val)
  /-- `<op>.{s,u,b}{32,64} d, a, b`. -/
  | ibin (op : IOp) (w : Width) (dst : Nat) (a b : Operand)
  /-- `mad.lo.{s32,s64} d, a, b, c`: the low half of `a * b`, plus `c`, wrapping. -/
  | madLo (w : Width) (dst : Nat) (a b c : Operand)
  /-- `mul.wide.u32 d, a, b`: the 64-bit product of two unsigned 32-bit values. -/
  | mulWideU32 (dst : Nat) (a b : Operand)
  /-- `cvt.u64.u32 d, a`: zero extension. -/
  | cvtU64U32 (dst : Nat) (a : Operand)
  /-- `cvt.u32.u64 d, a`: the low 32 bits. -/
  | cvtU32U64 (dst : Nat) (a : Operand)
  /-- `setp.<cmp>.{u,s}64 p, a, b` (`signed`: `.s64`). -/
  | setpI (cmp : Cmp) (signed : Bool) (dst : Nat) (a b : Operand)
  /-- `mov.b32 {lo, hi}, a`: the low and high 16 bits of `a`. -/
  | unpack (lo hi src : Nat)
  /-- `mov.b32 d, {lo, hi}`: `hi` in the high 16 bits of `d`, `lo` in the low. -/
  | pack (dst lo hi : Nat)
  /-- `mov.b64 {lo, hi}, a`: the low and high 32 bits of `a`; `_` (`none`) discards one. -/
  | unpack64 (lo hi : Option Nat) (src : Nat)
  /-- `ld.global.v4.b32 {d0, d1, d2, d3}, [a]`. -/
  | ldGlobalV4 (d0 d1 d2 d3 : Nat) (addr : Nat)
  /-- `st.global.v4.b32 [a], {v0, v1, v2, v3}`. -/
  | stGlobalV4 (addr : Nat) (v0 v1 v2 v3 : Operand)
  /-- `st.global.{b32,u32,s32,f32} [a+off], v`. -/
  | stGlobal (addr : Nat) (off : Int) (v : Operand)
  /-- `ld.global.{b16,b32,b64} d, [a]`: `bytes` (2, 4 or 8) little-endian bytes. -/
  | ldGlobal (bytes : Nat) (dst addr : Nat)
  /-- `st.global.b16 [a], v`. -/
  | stGlobal16 (addr src : Nat)
  /-- `add.f32` (`rn`: `add.rn.f32`, which the code generator may not contract). -/
  | fadd (rn : Bool) (dst : Nat) (a b : Operand)
  | fsub (rn : Bool) (dst : Nat) (a b : Operand)
  | fmul (rn : Bool) (dst : Nat) (a b : Operand)
  /-- `fma.rn.f32 d, a, b, c`. -/
  | ffma (dst : Nat) (a b c : Operand)
  /-- `fma.rm.f32 d, a, b, c`: rounded toward −∞. -/
  | ffmaRm (dst : Nat) (a b c : Operand)
  /-- `neg.f32 d, a`. -/
  | fneg (dst : Nat) (a : Operand)
  /-- `abs.f32 d, a`. -/
  | fabs (dst : Nat) (a : Operand)
  /-- `rcp.rn.f32 d, a`. -/
  | frcp (dst : Nat) (a : Operand)
  /-- `cvt.sat.f32.f32 d, a`. -/
  | fsat (dst : Nat) (a : Operand)
  /-- `ex2.approx.ftz.f32 d, a`: the semantics' parameter `ex2`. -/
  | fex2 (dst : Nat) (a : Operand)
  /-- `setp.<cmp>.f32 p, a, b`. -/
  | setp (cmp : Cmp) (dst : Nat) (a b : Operand)
  /-- `setp.nan.f32 p, a, b`: either operand is a NaN. -/
  | setpNan (dst : Nat) (a b : Operand)
  /-- `selp.{b32,u32,s32,f32} d, a, b, p`: `a` if `p`, else `b`. -/
  | selp (dst : Nat) (a b : Operand) (p : Nat)
  /-- `selp.b16 d, a, b, p`. -/
  | selp16 (dst a b p : Nat)
  /-- `cvt.f32.bf16 d, a`. -/
  | cvtF32Bf16 (dst src : Nat)
  /-- `cvt.rn.bf16x2.f32 d, a, b`: `a` rounded into the high half, `b` into the low. -/
  | cvtBf16x2 (dst : Nat) (a b : Operand)
  /-- `cvt.rn.bf16.f32 d, a`: `a` rounded to bf16, nearest even. -/
  | cvtBf16 (dst : Nat) (a : Operand)
  /-- `cvt.rs.satfinite.bf16x2.f32 d, a, b, r`: `a` rounded stochastically into the high
  half with the random bits `r[31:16]`, `b` into the low half with `r[15:0]`. -/
  | cvtRsBf16x2 (dst : Nat) (a b r : Operand)
  /-- `setp.<cmp>.bf16 p, a, b`. -/
  | setpBf16 (cmp : Cmp) (dst a b : Nat)
  /-- `abs.bf16 d, a`. -/
  | absBf16 (dst src : Nat)
  /-- `@p bra L` (`neg`: `@!p`), or `bra L` / `bra.uni L` without a guard; `target` is an
  index. -/
  | bra (guard : Option (Nat × Bool)) (target : Nat)
  /-- `ret`. -/
  | ret
  deriving Repr, Inhabited

structure Func where
  name : String
  params : List ParamTy
  /-- `.reqntid X, 1, 1`: the block size a launch must use. -/
  reqntid : Option Nat := none
  body : List Instr
  deriving Repr, Inhabited

structure Program where
  funcs : List Func
  deriving Repr, Inhabited

def Program.lookup (p : Program) (f : String) : Option Func :=
  p.funcs.find? (·.name == f)

end Ptx
