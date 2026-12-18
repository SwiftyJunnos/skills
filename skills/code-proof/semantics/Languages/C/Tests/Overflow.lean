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

public import C.Semantics.Run
public import Harness.C
meta import C.Semantics.Run
meta import Harness.C

/-! Unit tests of the overflow builtins `__builtin_add_overflow`,
`__builtin_sub_overflow`, `__builtin_mul_overflow` (`CLib.overflowOp`, the
C library entries `c::add_overflow` ...), against the pinned clang 21.1.0
(`Conformance/handwritten/overflow_builtins.c`, all three builds):
(overflowed, the value stored in the result). -/

@[expose] public section

namespace CTests.Overflow
open Cxx CLib

-- int32 result
#guard overflowOp .i32 (2147483647 + 1) == (true, -2147483648)
#guard overflowOp .i32 (-2147483648 - 1) == (true, 2147483647)
#guard overflowOp .i32 (126 + 1900) == (false, 2026)
-- int16 result of an unsigned and a signed operand
#guard overflowOp .i16 (3 * -4) == (false, -12)
#guard overflowOp .i16 (4294967295 * 1) == (true, -1)
#guard overflowOp .i16 (16384 * 2) == (true, -32768)
-- uint8 result of a negative difference
#guard overflowOp .u8 (3 - 10) == (true, 249)
#guard overflowOp .u8 (300 - 0) == (true, 44)
#guard overflowOp .u8 (10 - 3) == (false, 7)
-- int64, uint64 and __int128 results
#guard overflowOp .i64 (-9223372036854775808 - 1) == (true, 9223372036854775807)
#guard overflowOp .u64 (4294967296 * 4294967296) == (true, 0)
#guard overflowOp .i128 (9223372036854775807 * 9223372036854775807) ==
  (false, 85070591730234615847396907784232501249)

-- The library entries, through the case runner: `f(a, b)` stores
-- `__builtin_add_overflow(a, b, &r)` (int r) and returns `r * 2 + overflowed`,
-- `g(a, b)` the same for `__builtin_sub_overflow` into `uint8_t r`.
def i32 (z : Int) : Expr := .lit (.int .i32 z)

def fF : Func := { name := "f", params := [0, 1], body := .block [
  .decl 2 (.lib "c::add_overflow" [.var 0, .var 1, i32 0]),
  .ret (some (.bin .add (.bin .mul (.field (.var 2) 1) (i32 2)) (.conv .i32 (.field (.var 2) 0))))] }

def gF : Func := { name := "g", params := [0, 1], body := .block [
  .decl 2 (.lib "c::sub_overflow" [.var 0, .var 1, .lit (.int .u8 0)]),
  .ret (some (.bin .add (.conv .i32 (.field (.var 2) 1)) (.bin .mul (.conv .i32 (.field (.var 2) 0)) (i32 1000))))] }

def P : Program := { funcs := [fF, gF] }
def sigs : List (String × List C.CTy × C.CTy) := [("f", ([.int, .int], .int)), ("g", ([.int, .int], .int))]

def out (f : String) (args : List C.Arg) : String :=
  Harness.C.outcome (C.runCase P [] sigs 1000 f args)

-- 1 + 2 = 3, no overflow: 6
#guard out "f" [.int 1, .int 2] == "OK 6"
-- INT_MAX + 1 wraps to INT_MIN and overflows; the doubling then overflows: ub
#guard out "f" [.int 2147483647, .int 1] == "EXC ub"
-- -1073741825 + 0: 2 * r overflows
#guard out "f" [.int (-1073741825), .int 0] == "EXC ub"
-- 3 - 10 into uint8_t: 249, overflowed
#guard out "g" [.int 3, .int 10] == "OK 1249"
#guard out "g" [.int 10, .int 3] == "OK 7"

end CTests.Overflow
