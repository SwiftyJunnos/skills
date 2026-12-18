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

/-! Unit tests of locals declared without an initializer (`.declUninit`,
`Languages/C/README.md`, "Uninitialised locals"). The frontend admits
`T x;` only when every read follows an assignment on every path
(`c2lhl.py` `check_assigned`), so a translated program never reads one
early: these tests pin what the core does if a read did happen (`ub`, never a
value) and that the assignment makes it readable. The values are the pinned
clang 21.1.0's for the C shown (`Conformance/handwritten/uninit_locals.c`). -/

@[expose] public section

namespace CTests.Uninit
open Cxx C

def i32 (z : Int) : Expr := .lit (.int .i32 z)

/-- ```
int sign_of(int v) { int s; if (v < 0) s = -1; else s = 1; return s; }
``` -/
def signF : Func := { name := "sign_of", params := [0], body := .block [
  .declUninit 1,
  .ite (.cmp .lt (.var 0) (i32 0)) (.assign (.var 1) (i32 (-1))) (.assign (.var 1) (i32 1)),
  .ret (some (.var 1))] }

/-- What the frontend rejects (`reject/uninit_conditional.c`):
`int f(int n) { int x; if (n) x = 1; return x; }` -/
def earlyF : Func := { name := "early", params := [0], body := .block [
  .declUninit 1,
  .ite (.toBool (.var 0)) (.assign (.var 1) (i32 1)) .skip,
  .ret (some (.var 1))] }

/-- A fresh `int d;` each iteration: the previous iteration's value is not
read (`.declUninit` forgets it). -/
def freshF : Func := { name := "fresh", params := [0], body := .block [
  .decl 1 (i32 0),
  .loop (.cmp .lt (.var 1) (.var 0))
    (.block [.declUninit 2, .ite (.cmp .eq (.var 1) (i32 0)) (.assign (.var 2) (i32 5)) .skip,
             .ret (some (.var 2))])
    .skip,
  .ret (some (i32 0))] }

def P : Program := { funcs := [signF, earlyF, freshF] }
def sigs : List (String × List CTy × CTy) :=
  [("sign_of", ([.int], .int)), ("early", ([.int], .int)), ("fresh", ([.int], .int))]

def out (f : String) (args : List Arg) : String :=
  Harness.C.outcome (runCase P [] sigs 1000 f args)

#guard out "sign_of" [.int (-5)] == "OK -1"
#guard out "sign_of" [.int 7] == "OK 1"
-- assigned: a value; not assigned: undefined, never a value
#guard out "early" [.int 1] == "OK 1"
#guard out "early" [.int 0] == "EXC ub"
#guard out "fresh" [.int 1] == "OK 5"

example : (match runCase P [] sigs 1000 "early" [.int 0] with
    | .error (.ub _) => true | _ => false) = true := by decide +kernel

end CTests.Uninit
