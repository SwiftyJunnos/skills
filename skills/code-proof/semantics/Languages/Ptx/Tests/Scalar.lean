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
Unit tests of the scalar integer and memory forms: 32-bit arithmetic, `xor`, `mad.lo`, 64-bit equality and
unsigned `ge`, packing and unpacking, `selp.b16`, and 16/32/64-bit global loads and the
16-bit store. Expected values follow the PTX ISA 8.8; none is measured on the pinned GPU
yet.
-/

@[expose] public section

namespace PtxTests.Scalar
open Ptx PtxTests.Interp

/-! ## Integer operations -/

#guard iop32 .xor 0xF0F0 0xFF00 == 0x0FF0
#guard iop64 .xor 0xFFFFFFFF00000000 0xFFFF0000FFFF0000 == 0x0000FFFFFFFF0000
#guard iop32 .add 0xFFFFFFFF 2 == 1                          -- wraps
#guard iop32 .mulLo 0x10000 0x10001 == 0x10000               -- the low 32 bits
#guard iop32 .maxS 0xFFFFFFFF 0 == 0                         -- -1 < 0: signed
#guard iop32 .maxS 0xFFFFFFFE 0xFFFFFFFF == 0xFFFFFFFF       -- -2 < -1
#guard iop64 .and 0x123456789ABCDEF7 (0 - 16) == 0x123456789ABCDEF0
#guard cmpInt .eq false 5 5 && !cmpInt .eq false 5 6
#guard cmpInt .ne false 5 6 && !cmpInt .ne false 5 5
#guard cmpInt .ge false (0 - 1) 0 && !cmpInt .ge false 0 (0 - 1)   -- unsigned

-- `mad.lo.s32`: `3 * -768 + 2000 = -304`; `mad.lo.s64` wraps at 64 bits.
#guard runK [addr, .movImm 1 (.b32 3), .madLo .w32 2 (.reg 1) (.imm32 0xFFFFFD00) (.imm32 2000),
  st 0 2, .movImm 3 (.b64 0x0300000000000001),
  .madLo .w64 4 (.reg 3) (.imm64 0x100) (.imm64 5), .cvtU32U64 5 (.reg 4),
  .ibin .shrU .w64 6 (.reg 4) (.imm32 32), .cvtU32U64 7 (.reg 6), st 1 5, st 2 7, .ret] ==
  .ok [0xFFFFFED0, 0x105, 0, 0]

/-! ## Packing -/

-- `mov.b32 d, {lo, hi}`: the first element is the low half.
#guard runK [addr, .movImm 1 (.b16 0x1234), .movImm 2 (.b16 0xABCD), .pack 3 1 2, st 0 3,
  .ret] == .ok [0xABCD1234, 0, 0, 0]

-- `mov.b64 {lo, hi}, a`, with `_` for either half.
#guard runK [addr, .movImm 1 (.b64 0x1122334455667788), .unpack64 none (some 2) 1,
  .unpack64 (some 3) none 1, .unpack64 (some 4) (some 5) 1, st 0 2, st 1 3, st 2 4, st 3 5,
  .ret] == .ok [0x11223344, 0x55667788, 0x55667788, 0x11223344]

-- `selp.b16`.
#guard runK [addr, .movImm 1 (.b16 0x1111), .movImm 2 (.b16 0x2222),
  .setp .lt 3 (.imm32 0x3F800000) (.imm32 0x40000000), .selp16 4 1 2 3, .selp16 5 2 1 3,
  .pack 6 4 5, st 0 6, .ret] == .ok [0x22221111, 0, 0, 0]

/-! ## Scalar global memory -/

def words : List Instr :=
  [addr, .movImm 1 (.b32 0x44332211), .movImm 2 (.b32 0x88776655),
   .movImm 3 (.b32 0xCCBBAA99), st 0 1, st 1 2, st 2 3]

-- Little endian: the 16 bits at byte 2 are word 0's high half; 64 bits at byte 8 are
-- words 2 and 3.
#guard runK (words ++ [.ibin .add .w64 4 (.reg 0) (.imm64 2), .ldGlobal 2 5 4,
  .pack 6 5 5, .ibin .add .w64 7 (.reg 0) (.imm64 4), .ldGlobal 4 8 7,
  .ibin .add .w64 9 (.reg 0) (.imm64 8), .ldGlobal 8 10 9, .unpack64 (some 11) (some 12) 10,
  st 3 6, st 0 8, st 1 11, st 2 12, .ret]) ==
  .ok [0x88776655, 0xCCBBAA99, 0, 0x44334433]

-- 64 bits at byte 0: both words, the high one in the high half.
#guard runK (words ++ [.ldGlobal 8 4 0, .unpack64 (some 5) (some 6) 4,
  .ibin .shrU .w64 7 (.reg 4) (.imm32 32), .cvtU32U64 8 (.reg 7), st 3 8, st 0 6, st 1 5,
  .ret]) == .ok [0x88776655, 0x44332211, 0xCCBBAA99, 0x88776655]

-- `st.global.b16` writes two bytes and leaves the rest of the word.
#guard runK (words ++ [.ibin .add .w64 4 (.reg 0) (.imm64 2), .movImm 5 (.b16 0xBEEF),
  .stGlobal16 4 5, .ret]) == .ok [0xBEEF2211, 0x88776655, 0xCCBBAA99, 0]

-- Scalar accesses must be aligned to their size and inside an allocation.
#guard isUb (runK [addr, .ibin .add .w64 1 (.reg 0) (.imm64 2), .ldGlobal 4 2 1, .ret])
#guard isUb (runK [addr, .ibin .add .w64 1 (.reg 0) (.imm64 1), .ldGlobal 2 2 1, .ret])
#guard isUb (runK [addr, .ibin .add .w64 1 (.reg 0) (.imm64 4), .ldGlobal 8 2 1, .ret])
#guard isUb (runK [addr, .ibin .add .w64 1 (.reg 0) (.imm64 1), .movImm 2 (.b16 1),
  .stGlobal16 1 2, .ret])
#guard isUb (runK [addr, .ibin .add .w64 1 (.reg 0) (.imm64 16), .ldGlobal 2 2 1, .ret])

end PtxTests.Scalar
