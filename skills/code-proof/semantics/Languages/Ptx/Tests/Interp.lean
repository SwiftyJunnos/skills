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

public import Ptx.Semantics.Interp
meta import Ptx.Semantics.Interp

/-!
Unit tests of the PTX slice's interpreter. The expected values follow the PTX ISA 8.8
and IEEE 754; none is measured on the pinned GPU yet (the conformance programs carry
that evidence once the oracle runs).
-/

@[expose] public section

namespace PtxTests.Interp
open Ptx

def outBase : UInt64 := 0x1000

/-- A one-kernel program whose kernel takes the output buffer's address (`u64`). -/
def prog (body : List Instr) (reqntid : Option Nat := none) : Program :=
  { funcs := [{ name := "k", params := [.u64], reqntid, body }] }

def outBuf (words : Nat) : Alloc :=
  { base := outBase, bytes := (List.replicate (4 * words) (0 : UInt8)).toArray }

/-- Launch `body` on `grid × block` threads over a zeroed buffer of `words` words; its
words afterwards. -/
def runK (body : List Instr) (words : Nat := 4) (grid block : Nat := 1)
    (reqntid : Option Nat := none) (oracle : Nat → Nat := fun _ => 0)
    (ex2 : UInt32 → UInt32 := fun _ => 0)
    (nan : String → List UInt32 → UInt32 := fun _ _ => 0) : Except Abrupt (List UInt32) :=
  (launch (prog body reqntid) 1000 oracle ex2 nan "k"
    { grid, block, params := [bytesOfNat outBase.toNat 8], mem := [outBuf words] }).map
    fun mem => wordsOf ((mem.head?.map (·.bytes.toList)).getD [])

instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok x, .ok y => x == y
    | .error e, .error f => e == f
    | _, _ => false

def isUb : Except Abrupt α → Bool
  | .error (.ub _) => true
  | _ => false

def isLaunch : Except Abrupt α → Bool
  | .error (.launch _) => true
  | _ => false

/-- Load the buffer address into register 0. -/
def addr : Instr := .ldParam 0 0 0 8

/-- Store the 32-bit register `r` to word `i`. -/
def st (i r : Nat) : Instr := .stGlobal 0 (4 * i) (.reg r)

/-! ## Integer operations -/

-- `mul.hi.u64 x, 0xAAAAAAAAAAAAAAAB` then `shr.u64 _, 1` divides by 3, as a code generator
-- emits for a division by a constant; `max.s64` is signed; shifts clamp at the width.
#guard iop64 .mulHiU 10 0xAAAAAAAAAAAAAAAB >>> 1 == 3
#guard iop64 .maxS (0 - 1) 0 == 0
#guard iop64 .maxS 5 0 == 5
#guard iop64 .shl 1 64 == 0
#guard iop64 .shl 1 9 == 512
#guard iop64 .shrU 0x8000000000000000 63 == 1
#guard iop32 .shl 1 32 == 0
#guard iop32 .and 0x1234 31 == 0x14
#guard cmpInt .le true (0 - 1) 0 && !cmpInt .le false (0 - 1) 0
#guard runK [addr, .movImm 1 (.b64 0x123456789), .cvtU32U64 2 (.reg 1), st 0 2, .ret] ==
  .ok [0x23456789, 0, 0, 0]

-- `mul.wide.u32` keeps the high half; `cvt.u64.u32` zero-extends.
#guard runK [addr, .movImm 1 (.b32 0xFFFFFFFF), .mulWideU32 2 (.reg 1) (.imm32 16),
  .ibin .shrU .w64 3 (.reg 2) (.imm32 32), .cvtU64U32 4 (.reg 1),
  .ibin .add .w64 5 (.reg 3) (.reg 4), .ibin .shrU .w64 6 (.reg 5) (.imm32 32),
  .ibin .shl .w64 6 (.reg 6) (.imm32 2), .ibin .add .w64 7 (.reg 0) (.reg 6),
  .movImm 8 (.b32 7), .stGlobal 7 0 (.reg 8), .ret] == .ok [0, 7, 0, 0]

/-! ## Control flow and the launch -/

-- A counted loop: word 0 := 1 + 2 + 3 + 4.
#guard runK [addr, .movImm 1 (.b32 0), .movImm 2 (.b32 1),
  .ibin .add .w32 1 (.reg 1) (.reg 2), .ibin .add .w32 2 (.reg 2) (.imm32 1),
  .cvtU64U32 3 (.reg 2), .setpI .le false 4 (.reg 3) (.imm64 4),
  .bra (some (4, false)) 3, st 0 1, .ret] == .ok [10, 0, 0, 0]

-- `@!p bra`: taken when `p` is false.
#guard runK [addr, .movImm 1 (.b32 1), .movImm 9 (.b64 0),
  .setpI .lt false 4 (.reg 9) (.imm64 0), .bra (some (4, true)) 6,
  .movImm 1 (.b32 2), st 0 1, .ret] == .ok [1, 0, 0, 0]

-- Falling off the body without `ret` is outside the slice.
#guard match runK [addr] with | .error (.stuck _) => true | _ => false

-- Each thread writes word `ctaid * ntid + tid`.
def perThread : List Instr :=
  [addr, .movSreg 1 .ctaidX, .movSreg 2 .ntidX, .movSreg 3 .tidX,
   .ibin .mulLo .w32 4 (.reg 1) (.reg 2), .ibin .add .w32 4 (.reg 4) (.reg 3),
   .mulWideU32 5 (.reg 4) (.imm32 4), .ibin .add .w64 6 (.reg 0) (.reg 5),
   .ibin .add .w32 7 (.reg 4) (.imm32 100), .stGlobal 6 0 (.reg 7), .ret]

#guard runK perThread (grid := 2) (block := 2) == .ok [100, 101, 102, 103]
#guard runK perThread (grid := 2) (block := 2) (reqntid := some 2) == .ok [100, 101, 102, 103]
#guard isLaunch (runK perThread (grid := 1) (block := 4) (reqntid := some 2))
-- Two threads writing the same word: the conflict check.
#guard isUb (runK [addr, .movImm 1 (.b32 5), st 0 1, .ret] (block := 2))
-- One thread writing a word another reads.
#guard isUb (runK [addr, .movSreg 1 .tidX, .cvtU64U32 2 (.reg 1),
  .setpI .eq false 3 (.reg 2) (.imm64 0), .bra (some (3, false)) 7,
  .ldGlobalV4 4 5 6 8 0, .ret, st 0 1, .ret] (block := 2))

/-! ## Memory -/

-- A vector store then a vector load, little endian.
#guard runK [addr, .stGlobalV4 0 (.imm32 1) (.imm32 2) (.imm32 3) (.imm32 4),
  .ldGlobalV4 1 2 3 4 0, .ibin .add .w32 5 (.reg 1) (.reg 4), st 0 5, .ret] ==
  .ok [5, 2, 3, 4]
-- Misaligned and out-of-bounds accesses are `ub`.
#guard isUb (runK [addr, .ibin .add .w64 1 (.reg 0) (.imm64 4), .ldGlobalV4 2 3 4 5 1, .ret])
#guard isUb (runK [addr, .ibin .add .w64 1 (.reg 0) (.imm64 16), .ldGlobalV4 2 3 4 5 1, .ret])
#guard isUb (runK [addr, .movImm 1 (.b32 1), .stGlobal 0 2 (.reg 1), .ret])
-- A by-value byte-array parameter, read at an offset.
#guard (launch { funcs := [{ name := "k", params := [.u64, .bytes 16], body :=
    [addr, .ldParam 1 1 8 4, st 0 1, .ret] }] } 100 (fun _ => 0) (fun _ => 0) (fun _ _ => 0) "k"
    { grid := 1, block := 1, params := [bytesOfNat outBase.toNat 8, bytesOfNat 0 8 ++ bytesOfNat 42 8],
      mem := [outBuf 4] }).map (fun m => wordsOf ((m.head?.map (·.bytes.toList)).getD [])) ==
  .ok [42, 0, 0, 0]
-- Wrong parameter sizes: the driver refuses the launch.
#guard isLaunch (launch (prog [addr, .ret]) 100 (fun _ => 0) (fun _ => 0) (fun _ _ => 0) "k"
  { grid := 1, block := 1, params := [bytesOfNat 0 4], mem := [] })

/-! ## `f32` and `bf16` -/

#guard F32.rcp 0 0x40400000 == 0x3EAAAAAB        -- 1/3
#guard F32.rcp 0 0 == 0x7F800000                  -- 1/+0 = +inf
-- A NaN result is the chosen NaN; a choice that is not a NaN gives the canonical NaN.
#guard F32.rcp 0 0x7FC00000 == F32.canonicalNaN
#guard F32.rcp 0xFFA00001 0x7FC00000 == 0xFFA00001
#guard F32.add 0x7FC0BEEF 0x7F800000 0xFF800000 == 0x7FC0BEEF   -- inf - inf
#guard F32.mul 0x3F800000 0 0x7F800000 == F32.canonicalNaN     -- 0 * inf
#guard F32.add 0x7FC0BEEF 0x3F800000 0x3F800000 == 0x40000000   -- not a NaN: no choice
-- `neg` flips the sign bit; a NaN gives the chosen NaN.
#guard F32.neg 0 0x3F800000 == 0xBF800000
#guard F32.neg 0 0x80000000 == 0
#guard F32.neg 0 0xFFC00000 == F32.canonicalNaN
#guard F32.neg 0x7F800001 0xFFC00000 == 0x7F800001
-- `1 + 1.5·2^-24`: nearest gives `1 + 2^-23`, toward −∞ gives `1`.
#guard F32.fma 0 0x3F800000 0x33C00000 0x3F800000 == 0x3F800001
#guard F32.fmaRm 0 0x3F800000 0x33C00000 0x3F800000 == 0x3F800000
#guard F32.fmaRm 0 0xBF800000 0x33C00000 0xBF800000 == 0xBF800001
#guard F32.sat 0x7FC00000 == 0
#guard F32.sat 0x80000000 == 0
#guard F32.sat 0xC0400000 == 0
#guard F32.sat 0x40000000 == 0x3F800000
#guard F32.sat 0x3F000000 == 0x3F000000
#guard BF16.toF32 0 0x40E0 == 0x40E00000
#guard BF16.toF32 0 0xFF81 == F32.canonicalNaN
#guard BF16.toF32 0xFFC00001 0x7FC1 == 0xFFC00001
-- Ties to even: `1 + 2^-8` → `1`, `1 + 2^-7 + 2^-8` → `1 + 2^-6`.
#guard BF16.ofF32 0 0x3F808000 == 0x3F80
#guard BF16.ofF32 0 0x3F818000 == 0x3F82
#guard BF16.ofF32 0 0x3F808001 == 0x3F81
#guard BF16.ofF32 0 0x7F7FFFFF == 0x7F80          -- rounds past the largest bf16 to +inf
#guard BF16.ofF32 0 0xFFC00001 == BF16.canonicalNaN
#guard BF16.ofF32 0xFF81 0x7FC00000 == 0xFF81
#guard cmpBf16 .gt 0x40E1 0x40E0 && !cmpBf16 .gt 0x7FC0 0x3F80 && !cmpBf16 .gt 0x3F80 0x7FC0
#guard BF16.abs 0 0xC0E0 == 0x40E0
#guard BF16.abs 0 0xFFC0 == BF16.canonicalNaN
#guard BF16.abs 0xFFC1 0xFFC0 == 0xFFC1

-- `cvt.rn.bf16x2.f32 d, a, b`: `a` in the high half; `mov.b32 {lo, hi}` unpacks.
#guard runK [addr, .movImm 1 (.b32 0x3F818000), .movImm 2 (.b32 0x3F808000),
  .cvtBf16x2 3 (.reg 1) (.reg 2), .unpack 4 5 3, .cvtF32Bf16 6 4, .cvtF32Bf16 7 5,
  st 0 3, st 1 6, st 2 7, .ret] == .ok [0x3F823F80, 0x3F800000, 0x3F820000, 0]

-- The interpreter takes each NaN from `nan`, by mnemonic and operand bits.
#guard runK [addr, .movImm 1 (.b32 0x7F800000), .movImm 2 (.b32 0xFF800000),
  .fadd true 3 (.reg 1) (.reg 2), .fmul false 4 (.reg 1) (.imm32 0), st 0 3, st 1 4, .ret]
  (nan := fun op args => if op == "add.rn.f32" && args == [0x7F800000, 0xFF800000] then 0x7FC0BEEF
    else if op == "mul.f32" && args == [0x7F800000, 0] then 0xFFC00001 else 0) ==
  .ok [0x7FC0BEEF, 0xFFC00001, 0, 0]
-- `cvt.rn.bf16x2.f32` takes a bf16 NaN as the high half of the choice.
#guard runK [addr, .movImm 1 (.b32 0x7FC00000), .movImm 2 (.b32 0x3F800000),
  .cvtBf16x2 3 (.reg 1) (.reg 2), st 0 3, .ret]
  (nan := fun op _ => if op == "cvt.rn.bf16x2.f32" then 0xFFC10000 else 0) ==
  .ok [0xFFC13F80, 0, 0, 0]

-- `ex2.approx.ftz.f32` is the parameter.
#guard runK [addr, .movImm 1 (.b32 0x3F800000), .fex2 2 (.reg 1), st 0 2, .ret]
  (ex2 := fun w => w + 1) == .ok [0x3F800001, 0, 0, 0]

/-! ## Contraction -/

-- `x * y + z` without rounding modifiers: rounded twice (choice 0) or fused (choice 1).
-- `(1 + 2^-12)^2 - 1`: the product's `2^-24` is lost by rounding, kept by fusing.
def contract : List Instr :=
  [addr, .movImm 1 (.b32 0x3F800800), .fmul false 2 (.reg 1) (.reg 1),
   .fadd false 3 (.reg 2) (.imm32 0xBF800000), st 0 3, .ret]

#guard runK contract (oracle := fun _ => 0) == .ok [0x3A000000, 0, 0, 0]
#guard runK contract (oracle := fun _ => 1) == .ok [0x3A000400, 0, 0, 0]
#guard choices (prog contract) 100 (fun _ => 0) (fun _ _ => 0) "k"
  { grid := 1, block := 1, params := [bytesOfNat outBase.toNat 8], mem := [outBuf 4] } == 1
-- With `.rn` there is no choice.
#guard runK [addr, .movImm 1 (.b32 0x3F800800), .fmul true 2 (.reg 1) (.reg 1),
  .fadd false 3 (.reg 2) (.imm32 0xBF800000), st 0 3, .ret] (oracle := fun _ => 1) ==
  .ok [0x3A000000, 0, 0, 0]

end PtxTests.Interp
