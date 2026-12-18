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

public import Ptx.Tests.Interp
meta import Ptx.Tests.Interp

/-!
Unit tests of `abs.f32`, `setp.nan.f32`, `cvt.rn.bf16.f32` and the stochastic rounding
of `cvt.rs.satfinite.bf16x2.f32`. Expected values follow the PTX ISA 8.8 ("cvt": `.rs`
rounds toward or away from zero by the carry out of the discarded mantissa bits plus the
random bits; `.satfinite` clamps to the largest finite value) and IEEE 754; none is
measured on the pinned GPU yet.
-/

@[expose] public section

namespace PtxTests.Rounding
open Ptx PtxTests.Interp

/-! ## `abs.f32`, `setp.nan.f32` -/

#guard F32.abs 0 0xBF800000 == 0x3F800000
#guard F32.abs 0 0x80000000 == 0                    -- -0
#guard F32.abs 0 0x80000001 == 1                    -- a subnormal is kept (no `.ftz`)
#guard F32.abs 0 0xFF800000 == 0x7F800000
#guard F32.abs 0 0xFFC00000 == F32.canonicalNaN     -- a NaN gives the chosen NaN
#guard F32.abs 0xFFC00001 0x7FC00000 == 0xFFC00001

#guard runK [addr, .setpNan 1 (.imm32 0x7FC00000) (.imm32 0x3F800000),
  .setpNan 2 (.imm32 0x3F800000) (.imm32 0xFF800001),
  .setpNan 3 (.imm32 0x7F800000) (.imm32 0x3F800000),
  .selp 4 (.imm32 1) (.imm32 0) 1, .selp 5 (.imm32 1) (.imm32 0) 2,
  .selp 6 (.imm32 1) (.imm32 0) 3, st 0 4, st 1 5, st 2 6, .ret] == .ok [1, 1, 0, 0]

/-! ## `cvt.rn.bf16.f32` -/

-- Halfway between 1 and the next bf16 rounds to even; above halfway rounds up; past the
-- largest bf16 gives +inf.
#guard runK [addr, .cvtBf16 1 (.imm32 0x3F808000), .cvtBf16 2 (.imm32 0x3F818000),
  .pack 3 1 2, .cvtBf16 4 (.imm32 0x7F7FFFFF), .cvtBf16 5 (.imm32 0xFFC00000), .pack 6 4 5,
  st 0 3, st 1 6, .ret] (nan := fun _ _ => 0xFFC10000) == .ok [0x3F823F80, 0xFFC17F80, 0, 0]

/-! ## Stochastic rounding -/

-- Half an ulp of bf16 discarded (`0x8000`): rounds up exactly when the random bits
-- reach the other half.
#guard BF16.ofF32Rs 0 0x7FFF 0x3F808000 == 0x3F80
#guard BF16.ofF32Rs 0 0x8000 0x3F808000 == 0x3F81
#guard BF16.ofF32Rs 0 0 0x3F80FFFF == 0x3F80
#guard BF16.ofF32Rs 0 1 0x3F80FFFF == 0x3F81
#guard BF16.ofF32Rs 0 0xFFFF 0x3F800000 == 0x3F80   -- nothing discarded: never up
-- Away from zero for negative values: the magnitude grows.
#guard BF16.ofF32Rs 0 0x8000 0xBF808000 == 0xBF81
#guard BF16.ofF32Rs 0 0x7FFF 0xBF808000 == 0xBF80
-- `.satfinite`: the largest finite value is kept; anything larger, infinities included,
-- gives it with the input's sign.
#guard BF16.ofF32Rs 0 0xFFFF 0x7F7F0000 == 0x7F7F
#guard BF16.ofF32Rs 0 1 0x7F7EFFFF == 0x7F7F
#guard BF16.ofF32Rs 0 0 0x7F7F0001 == 0x7F7F
#guard BF16.ofF32Rs 0 0 0x7F800000 == 0x7F7F
#guard BF16.ofF32Rs 0 0 0xFF800000 == 0xFF7F
#guard BF16.ofF32Rs 0 0xFFFF 0xFF7FFFFF == 0xFF7F
-- Subnormals (no `.ftz`): a carry from the largest subnormal reaches the smallest normal.
#guard BF16.ofF32Rs 0 1 0x007FFFFF == 0x0080
#guard BF16.ofF32Rs 0 0 0x007FFFFF == 0x007F
#guard BF16.ofF32Rs 0 0xFFFF 0x00000001 == 0x0001
#guard BF16.ofF32Rs 0 0xFFFE 0x00000001 == 0x0000
#guard BF16.ofF32Rs 0 0xFFFF 0x80000000 == 0x8000   -- -0 stays -0
-- A NaN gives the chosen NaN.
#guard BF16.ofF32Rs 0 0 0x7FC00000 == BF16.canonicalNaN
#guard BF16.ofF32Rs 0xFFC1 0 0x7FC00000 == 0xFFC1

-- `cvt.rs.satfinite.bf16x2.f32 d, a, b, r`: `a` into the high half with `r[31:16]`, `b`
-- into the low half with `r[15:0]`.
#guard runK [addr, .movImm 1 (.b32 0x80007FFF),
  .cvtRsBf16x2 2 (.imm32 0x3F808000) (.imm32 0x3F808000) (.reg 1),
  .movImm 3 (.b32 0x7FFF8000),
  .cvtRsBf16x2 4 (.imm32 0x3F808000) (.imm32 0xC0408000) (.reg 3), st 0 2, st 1 4, .ret] ==
  .ok [0x3F813F80, 0x3F80C041, 0, 0]

end PtxTests.Rounding
