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
Unit tests that isolate single rules the other tests reach only together: how a fusable
product travels between registers (the contraction rule of `Ptx/Semantics/Interp.lean`),
`selp`, `setp.ne` on NaN, and alignment apart from bounds. Expected values follow the PTX
ISA 8.8 and IEEE 754; they kill the mutants in `Conformance/mutants.py` that the other
tests do not reach.
-/

@[expose] public section

namespace PtxTests.Rules
open Ptx PtxTests.Interp

-- `x = 1 + 2^-12`. `neg` passes the product on, negated: fused `fma(-x, x, 1)` is
-- `-(2^-11 + 2^-24)`; separately rounded it is `-2^-11`.
def negProd : List Instr :=
  [addr, .movImm 1 (.b32 0x3F800800), .fmul false 2 (.reg 1) (.reg 1), .fneg 3 (.reg 2),
   .fadd false 4 (.reg 3) (.imm32 0x3F800000), st 0 4, .ret]

#guard runK negProd (oracle := fun _ => 1) == .ok [0xBA000400, 0, 0, 0]
#guard runK negProd (oracle := fun _ => 0) == .ok [0xBA000000, 0, 0, 0]

-- `mov` passes the product on unchanged.
#guard runK [addr, .movImm 1 (.b32 0x3F800800), .fmul false 2 (.reg 1) (.reg 1), .mov 3 2,
  .fadd false 4 (.reg 3) (.imm32 0xBF800000), st 0 4, .ret] (oracle := fun _ => 1) ==
  .ok [0x3A000400, 0, 0, 0]

-- Overwriting a register that holds a product drops the product: `2 - 1`, no choice.
#guard runK [addr, .movImm 1 (.b32 0x3F800800), .fmul false 2 (.reg 1) (.reg 1),
  .movImm 2 (.b32 0x40000000), .fadd false 3 (.reg 2) (.imm32 0xBF800000), st 0 3, .ret]
  (oracle := fun _ => 1) == .ok [0x3F800000, 0, 0, 0]

-- `selp d, a, b, p` is `a` when `p` holds.
#guard runK [addr, .movImm 1 (.b32 0x3F800000), .setp .lt 2 (.reg 1) (.imm32 0x40000000),
  .selp 3 (.imm32 7) (.imm32 9) 2, .setp .gt 4 (.reg 1) (.imm32 0x40000000),
  .selp 5 (.imm32 7) (.imm32 9) 4, st 0 3, st 1 5, .ret] == .ok [7, 9, 0, 0]

-- `setp.ne` is ordered: false when an operand is NaN.
#guard !cmpHolds .ne 0x7FC00000 0x3F800000 && cmpHolds .ne 0x3F800000 0x40000000

-- A misaligned vector load inside the allocation is `ub` too.
#guard isUb (runK [addr, .ibin .add .w64 1 (.reg 0) (.imm64 4), .ldGlobalV4 2 3 4 5 1, .ret]
  (words := 8))

end PtxTests.Rules
