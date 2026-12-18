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

public import Core.Interp
meta import Core.Interp

/-! Unit tests of the interpreter on small programs, each with the result clang
gives the equivalent C++ (shown above each program). -/

@[expose] public section

namespace CxxTests.Interp
open Cxx

def noLib : Lib := fun f _ => throw (.stuck s!"no library function {f}")

def i32 (z : Int) : Expr := .lit (.int .i32 z)
def i64 (z : Int) : Expr := .lit (.int .i64 z)

def runMain (P : Program) (args : List Val := []) (oracle : Nat → Nat := fun _ => 0) :
    Except Abrupt Val :=
  run P noLib 10000 oracle "main" args

def isOkVal (r : Except Abrupt Val) (v : Val) : Bool :=
  match r with
  | .ok w => w == v
  | .error _ => false

def isUb (r : Except Abrupt Val) : Bool :=
  match r with
  | .error (.ub _) => true
  | _ => false

def isFault (r : Except Abrupt Val) : Bool :=
  match r with
  | .error (.fault _) | .error (.exn _) => true
  | _ => false

/-- `int64_t s = 0; for (int32_t i = 0; i < 10; ++i) { if (i == 3) continue;
if (i == 8) break; s += i; } return s;`  → 0+1+2+4+5+6+7 = 25 -/
def loopProg : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .decl 0 (i64 0),
    .decl 1 (i32 0),
    .loop (.cmp .lt (.var 1) (i32 10))
      (.block [
        .ite (.cmp .eq (.var 1) (i32 3)) .cont .skip,
        .ite (.cmp .eq (.var 1) (i32 8)) .brk .skip,
        .assign (.var 0) (.bin .add (.var 0) (.conv .i64 (.var 1)))])
      (.assign (.var 1) (.bin .add (.var 1) (i32 1))),
    .ret (some (.var 0))] }] }

#guard isOkVal (runMain loopProg) (.int .i64 25)
-- The kernel runs the interpreter (refutation by computation).
example : isOkVal (run loopProg noLib 64 (fun _ => 0) "main" []) (.int .i64 25) = true := by
  decide +kernel

/-- `int32_t x = INT32_MAX; return x + 1;` is undefined behaviour. -/
def overflowProg : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .decl 0 (i32 2147483647),
    .ret (some (.bin .add (.var 0) (i32 1)))] }] }

#guard isUb (runMain overflowProg)

/-- `uint32_t x = 0; return x - 1;` wraps: 4294967295. -/
def wrapProg : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .decl 0 (.lit (.int .u32 0)),
    .ret (some (.bin .sub (.var 0) (.lit (.int .u32 1))))] }] }

#guard isOkVal (runMain wrapProg) (.int .u32 4294967295)

/-- `std::vector<int32_t> v{1, 2, 3}; v[1] = 7; return v[1] + v[2];` → 10;
and `v[3]` is undefined. -/
def vecProg (i : Int) : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .decl 0 (.mkSeq (.int .i32) [i32 1, i32 2, i32 3]),
    .assign (.index (.var 0) (.lit (.int .u64 1))) (i32 7),
    .ret (some (.bin .add (.index (.var 0) (.lit (.int .u64 1)))
                          (.index (.var 0) (.lit (.int .u64 i)))))] }] }

#guard isOkVal (runMain (vecProg 2)) (.int .i32 10)
#guard isUb (runMain (vecProg 3))

/-- `struct R { int64_t a; int64_t b; }; R r{1, 2}; r.b = r.a + 5; return r;`
→ R{1, 6}; and records compare lexicographically: `R{1, 6} < R{2, 0}`. -/
def recProg : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .decl 0 (.mkRecord "R" [i64 1, i64 2]),
    .assign (.field (.var 0) 1) (.bin .add (.field (.var 0) 0) (i64 5)),
    .ret (some (.cmp .lt (.var 0) (.mkRecord "R" [i64 2, i64 0])))] }] }

#guard isOkVal (runMain recProg) (.bool true)

/-- A user function call: `int64_t add1(int64_t x) { return x + 1; }`. -/
def callProg : Program := { funcs := [
  { name := "add1", params := [0], body := .ret (some (.bin .add (.var 0) (i64 1))) },
  { name := "main", params := [0], body := .ret (some (.call "add1" [.call "add1" [.var 0]])) }] }

#guard isOkVal (runMain callProg [.int .i64 40]) (.int .i64 42)

/-- `CHECK(false); return 1;`: crashes or continues, by the oracle. -/
def checkProg : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .check (.lit (.bool false)),
    .ret (some (i32 1))] }] }

#guard isFault (runMain checkProg (oracle := fun _ => 0))
#guard isOkVal (runMain checkProg (oracle := fun _ => 1)) (.int .i32 1)

/-- Iterating an unordered set: the first element is the oracle's choice. -/
def usetProg : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .decl 0 (.lit (.uset (.int .i32) [.int .i32 10, .int .i32 20, .int .i32 30])),
    .forEach 1 (.var 0) (.ret (some (.var 1)))] }] }

#guard isOkVal (runMain usetProg (oracle := fun _ => 0)) (.int .i32 10)
#guard isOkVal (runMain usetProg (oracle := fun _ => 2)) (.int .i32 30)

/-- Bytes compare as unsigned: `std::string("\x80") > std::string("a")`. -/
def bytesProg : Program := { funcs := [{
  name := "main", params := [], body :=
    .ret (some (.cmp .gt (.lit (.bytes [0x80])) (.lit (.bytes [0x61])))) }] }

#guard isOkVal (runMain bytesProg) (.bool true)

end CxxTests.Interp

namespace ScopeTests
open Cxx CxxTests.Interp

/-- A library whose `throw` throws. -/
def throwLib : Lib := fun f _ =>
  if f == "throw" then throw (.exn "E") else throw (.stuck s!"no library function {f}")

def runT (P : Program) : Except Abrupt Val := run P throwLib 10000 (fun _ => 0) "main" []

/-- A scope's cleanup runs on `break` and on normal ends, in a loop:
`for (i = 0; i < 5; ++i) { Guard g; if (i == 3) break; s += 1; }` with `~Guard`
counting into `c`: s = 3, c = 4. -/
def loopScope : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .decl 0 (i32 0), .decl 1 (i32 0), .decl 2 (i32 0),
    .loop (.cmp .lt (.var 2) (i32 5))
      (.scope
        (.block [.ite (.cmp .eq (.var 2) (i32 3)) .brk .skip,
                 .assign (.var 0) (.bin .add (.var 0) (i32 1))])
        (.assign (.var 1) (.bin .add (.var 1) (i32 1))))
      (.assign (.var 2) (.bin .add (.var 2) (i32 1))),
    .ret (some (.mkSeq (.int .i32) [.var 0, .var 1]))] }] }

#guard isOkVal (runT loopScope) (.seq (.int .i32) [.int .i32 3, .int .i32 4])

/-- `return x;` evaluates `x` before the cleanup (which changes `x`) runs. -/
def retScope : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .decl 0 (i32 5),
    .scope (.ret (some (.var 0))) (.assign (.var 0) (i32 99))] }] }

#guard isOkVal (runT retScope) (.int .i32 5)

/-- An exception leaving a scope runs its cleanup before the handler. -/
def exnScope : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .decl 0 (i32 0),
    .tryAll (.scope (.eval (.lib "throw" [])) (.assign (.var 0) (i32 7))) .skip,
    .ret (some (.var 0))] }] }

#guard isOkVal (runT exnScope) (.int .i32 7)

/-- A cleanup that throws ends the program (`std::terminate`), even inside a try. -/
def throwingCleanup : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .tryAll (.scope .skip (.eval (.lib "throw" []))) .skip,
    .ret (some (i32 0))] }] }

#guard (match runT throwingCleanup with | .error (.fault "std::terminate") => true | _ => false)

/-- Nested scopes clean up innermost first. -/
def nested : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .decl 0 (i32 0),
    .tryAll (.scope (.scope (.eval (.lib "throw" []))
        (.assign (.var 0) (.bin .add (.bin .mul (.var 0) (i32 10)) (i32 1))))
      (.assign (.var 0) (.bin .add (.bin .mul (.var 0) (i32 10)) (i32 2)))) .skip,
    .ret (some (.var 0))] }] }

#guard isOkVal (runT nested) (.int .i32 12)

end ScopeTests

namespace TryStdTests
open Cxx CxxTests.Interp

/-- `throw` throws an exception whose type is the argument's bytes. -/
def tagLib : Lib := fun f args =>
  match f, args with
  | "throw", [.bytes bs] => throw (.exn (String.fromUTF8! (ByteArray.mk bs.toArray)))
  | _, _ => throw (.stuck s!"no library function {f}")

def runS (P : Program) : Except Abrupt Val := run P tagLib 10000 (fun _ => 0) "main" []

def thr (tag : String) : Stmt := .eval (.lib "throw" [.lit (.bytes tag.toUTF8.toList)])

/-- `try { throw T; } catch (const std::exception& e) { r = 1; } catch (...) { r = 2; }`
for a `T` given by its tag; the handler's variable holds the tag. -/
def tagged (tag : String) (k : Option Stmt) : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .decl 0 (i32 0), .decl 1 (.lit (.bytes [])),
    .tryStd 1 (thr tag) (.assign (.var 0) (i32 1)) k,
    .ret (some (.mkRecord "r" [.var 0, .var 1]))] }] }

#guard isOkVal (runS (tagged "std::runtime_error" none))
  (.record "r" [.int .i32 1, .bytes "std::runtime_error".toUTF8.toList])
#guard isOkVal (runS (tagged "throw std::logic_error" (some (.assign (.var 0) (i32 2)))))
  (.record "r" [.int .i32 1, .bytes "throw std::logic_error".toUTF8.toList])
-- A type that does not derive from std::exception: `catch (...)`, or it passes through.
#guard isOkVal (runS (tagged "nonstd int" (some (.assign (.var 0) (i32 2)))))
  (.record "r" [.int .i32 2, .bytes []])
#guard isOkVal (runS (tagged "throw nonstd int" (some (.assign (.var 0) (i32 2)))))
  (.record "r" [.int .i32 2, .bytes []])
#guard (match runS (tagged "nonstd int" none) with | .error (.exn "nonstd int") => true | _ => false)

/-- An exception from the typed handler is not caught by the `catch (...)` after it. -/
def fromHandler : Program := { funcs := [{
  name := "main", params := [], body := .block [
    .decl 0 (i32 0), .decl 1 (.lit (.bytes [])),
    .tryAll
      (.tryStd 1 (thr "std::runtime_error") (thr "std::logic_error") (some (.assign (.var 0) (i32 2))))
      (.assign (.var 0) (.bin .add (.var 0) (i32 10))),
    .ret (some (.var 0))] }] }

#guard isOkVal (runS fromHandler) (.int .i32 10)

end TryStdTests
