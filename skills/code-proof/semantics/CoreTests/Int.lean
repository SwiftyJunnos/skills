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

public import Core.Int

/-! Unit tests of the integer rules, each against a value clang computes. -/

@[expose] public section

namespace CxxTests.Int
open Cxx

-- ranges
example : IntKind.i32.max = 2147483647 := by decide
example : IntKind.i64.min = -9223372036854775808 := by decide
example : IntKind.u64.max = 18446744073709551615 := by decide
-- signed overflow is undefined; unsigned wraps
example : binop .i32 .add 2147483647 1 = none := by decide
example : binop .u32 .add 4294967295 1 = some 0 := by decide
example : binop .u64 .sub 0 1 = some 18446744073709551615 := by decide
-- truncating division and remainder; INT_MIN / -1 is undefined
example : binop .i32 .div (-7) 2 = some (-3) := by decide
example : binop .i32 .rem (-7) 2 = some (-1) := by decide
example : binop .i32 .div 7 0 = none := by decide
example : binop .i64 .div (-9223372036854775808) (-1) = none := by decide
example : binop .i64 .rem (-9223372036854775808) (-1) = none := by decide
-- shifts (C++20)
example : binop .i32 .shl (-1) 31 = some (-2147483648) := by decide
example : binop .i32 .shl 1 32 = none := by decide
example : binop .i32 .shr (-8) 1 = some (-4) := by decide
example : binop .u8 .shl 255 1 = some 254 := by decide
-- bitwise
example : binop .i32 .band (-1) 6 = some 6 := by decide
example : binop .i8 .bxor (-128) 127 = some (-1) := by decide
example : binop .u16 .bor 0x0f00 0x00f0 = some 0x0ff0 := by decide
-- conversions: modulo 2ⁿ
example : convert .i32 4294967295 = -1 := by decide
example : convert .u64 (-1) = 18446744073709551615 := by decide
example : convert .i8 200 = -56 := by decide
example : complement .u8 0 = 255 := by decide
example : complement .i32 0 = -1 := by decide
example : negate .i64 (-9223372036854775808) = none := by decide

end CxxTests.Int
