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

public import C.Lib.Std

/-! Unit tests of C17's `<<` (`CLib.shl`, C17 6.5.7p3-4), each against the
pinned clang 21.1.0 (`Languages/C/oracle.toml`): a value from all three
builds, or `none` where the sanitized build reports undefined behaviour
(measured, `Conformance/handwritten/shifts.c`). -/

@[expose] public section

namespace CTests.Shl
open Cxx CLib

-- signed: defined while the result fits
example : shl .i32 1 30 = some 1073741824 := by decide
example : shl .i32 0 31 = some 0 := by decide
example : shl .i64 1 62 = some 4611686018427387904 := by decide
-- signed: into the sign bit, past it, or of a negative value: undefined
-- (C++20 defines all three: `binop .i32 .shl (-1) 31` is `some`)
example : shl .i32 1 31 = none := by decide
example : shl .i32 3 30 = none := by decide
example : shl .i32 (-1) 0 = none := by decide
example : shl .i64 (-4) 2 = none := by decide
example : shl .i128 1 127 = none := by decide
-- unsigned: modulo 2^N
example : shl .u32 4294967295 4 = some 4294967280 := by decide
example : shl .u64 18446744073709551615 63 = some 9223372036854775808 := by decide
example : shl .u128 3 127 = some (2 ^ 127) := by decide
-- the count: 0..N-1, of the promoted left operand's width
example : shl .u32 1 32 = none := by decide
example : shl .u32 1 (-1) = none := by decide
example : shl .i32 1 4294967297 = none := by decide
example : shl .u128 1 128 = none := by decide

end CTests.Shl
