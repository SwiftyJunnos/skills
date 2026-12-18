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

public import Cpp.Semantics.Run
public import Harness.Cpp
meta import Cpp.Semantics.Run
meta import Harness.Cpp

/-! Unit tests of the Cpp slice (the core interpreter with the Cpp library and
the case runner), each against what the pinned clang++ 21.1.0 gives for the
C++20 program shown above it (`Languages/Cpp/oracle.toml`). -/

@[expose] public section

namespace CppTests.Run
open Cxx Cpp

def i32 (z : Int) : Expr := .lit (.int .i32 z)

def structs : List (String × List CppTy) := [("ns::Buf", [.array (.int .i32) 3, .int .i32])]

/-- ```cpp
namespace ns {
struct Buf { int32_t a[3]; int32_t len; };
void inc(int32_t& x) { x += 1; }
}
int32_t sum(ns::Buf s) {
  int32_t t = 0;
  for (int32_t i = 0; i < s.len; i++) t += s.a[i];
  return t;
}
int32_t first(ns::Buf s, int32_t n) {
  if (n < 1) std::abort();
  ns::inc(s.a[0]);
  return s.a[n - 1];
}
``` -/
def incF : Func := { name := "ns::inc", params := [0], body := .block [
  .assign (.var 0) (.bin .add (.var 0) (i32 1)),
  .ret (some (.mkRecord "$out" [.lit .unit, .var 0]))] }

def sumF : Func := { name := "sum", params := [0], body := .block [
  .decl 1 (i32 0),
  .block [.decl 2 (i32 0),
    .loop (.cmp .lt (.var 2) (.field (.var 0) 1))
      (.assign (.var 1) (.bin .add (.var 1) (.index (.field (.var 0) 0) (.var 2))))
      (.assign (.var 2) (.bin .add (.var 2) (i32 1)))],
  .ret (some (.var 1))] }

def firstF : Func := { name := "first", params := [0, 1], body := .block [
  .ite (.cmp .lt (.var 1) (i32 1)) (.eval (.lib "cpp::abort" [])) .skip,
  .block [
    .decl 2 (.call "ns::inc" [.index (.field (.var 0) 0) (i32 0)]),
    .assign (.index (.field (.var 0) 0) (i32 0)) (.field (.var 2) 1)],
  .ret (some (.index (.field (.var 0) 0) (.bin .sub (.var 1) (i32 1))))] }

def P : Program := { funcs := [incF, sumF, firstF] }
def sigs : List (String × List CppTy × CppTy) :=
  [("sum", ([.struct "ns::Buf"], .int .i32)),
   ("first", ([.struct "ns::Buf", .int .i32], .int .i32))]

def out (f : String) (args : List Arg) : String :=
  Harness.Cpp.outcome (runCase P structs sigs 1000 f args)

-- sum({{1,2,3},3}) = 6; a short array argument is padded with zeros
#guard out "sum" [.list [.list [.int 1, .int 2, .int 3], .int 3]] == "OK 6"
#guard out "sum" [.list [.list [.int 5], .int 3]] == "OK 5"
-- len 4 reads a[3] of int32_t[3]: undefined
#guard out "sum" [.list [.list [.int 1, .int 2, .int 3], .int 4]] == "EXC ub"
-- INT32_MAX + 1 is undefined
#guard out "sum" [.list [.list [.int 2147483647, .int 1], .int 2]] == "EXC ub"
#guard out "first" [.list [.list [.int 7], .int 1], .int 0] == "EXC abort"
-- ns::inc increments s.a[0] via copy-in/copy-out
#guard out "first" [.list [.list [.int 7, .int 8], .int 2], .int 1] == "OK 8"
#guard out "first" [.list [.list [.int 7, .int 8], .int 2], .int 2] == "OK 8"
-- an argument outside int32_t is a malformed case
#guard out "sum" [.list [.list [.int 2147483648], .int 1]] |>.startsWith "STUCK"

def isOk (r : Except Abrupt Val) (v : Val) : Bool :=
  match r with
  | .ok w => w == v
  | .error _ => false

def isAbort (r : Except Abrupt Val) : Bool :=
  match r with
  | .error (.fault "abort") => true
  | _ => false

def isUb (r : Except Abrupt Val) : Bool :=
  match r with
  | .error (.ub _) => true
  | _ => false

-- The kernel runs the interpreter (refutation by computation).
example : isOk (runCase P structs sigs 1000 "sum" [.list [.list [.int 1, .int 2, .int 3], .int 3]])
    (.int .i32 6) = true := by
  decide +kernel
example : isOk (runCase P structs sigs 1000 "first" [.list [.list [.int 7, .int 8], .int 2], .int 1])
    (.int .i32 8) = true := by
  decide +kernel
example : isAbort (runCase P structs sigs 1000 "first" [.list [.list [.int 7], .int 1], .int 0]) = true := by
  decide +kernel
example : isUb (runCase P structs sigs 1000 "sum" [.list [.list [.int 1, .int 2, .int 3], .int 4]]) = true := by
  decide +kernel

end CppTests.Run
