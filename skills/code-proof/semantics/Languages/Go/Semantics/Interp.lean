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

public import Go.Semantics.Syntax

/-!
# The interpreter: the definition of the Go slice's semantics

Executable and structurally recursive on fuel, like `Core/Interp.lean` and
`Languages/Python/Semantics/Interp.lean`. Deterministic.

Outcomes: the function's results, or an abrupt end. A Go panic is
`panic kind`: `index` (`runtime error: index out of range`), `slice`
(`runtime error: slice bounds out of range`) or `explicit` (a `panic(...)`
call); its message is not modelled. `stuck` is outside the slice (a divergence
whenever it is reached); `outOfFuel` bounds the run; `resource` is a slice
longer than `seqLimit` (the drivers discard it).

Fuel is a step budget for the whole run (`St.steps`): every expression,
statement, list element and call evaluated costs one step (`tick`), and the
slice operations cost one more step per `chunk` elements they traverse or copy
(`charge`), so the work of a run is bounded by its fuel however its loops and
calls nest (a fuel that only bounded the recursion depth would let `k` nested
loops run `fuel^k` iterations). The structural argument of `eval`/`exec` is the
same number: every level ticks before it descends, so the budget runs out no
later than the depth does; either is `outOfFuel`.

Evaluation order: left to right. The Go spec fixes only the order of calls
and logical operations ("Order of evaluation"); gc evaluates the calls of an
expression before its index and slice operations. The frontend rejects every
expression where that could be observed (two operations that may panic
differently, or a call and an operation that may panic, neither inside the
other), so left to right agrees with gc on every accepted program.

Each rule cites the Go 1.27 specification ("spec", go.dev/ref/spec).
-/

@[expose] public section

namespace Go

inductive Abrupt where
  | brk
  | cont
  | ret (vs : List Val)
  /-- A run-time panic of kind `index` or `slice`, or `explicit` (`panic(v)`). -/
  | panic (kind : String)
  | stuck (why : String)
  /-- A slice longer than `seqLimit`: the pinned Go's outcome depends on the
  machine's memory (a result or a fatal out-of-memory error). -/
  | resource (why : String)
  | outOfFuel
  deriving Repr, BEq, Inhabited

structure St where
  locals : List (Nat × Val) := []
  /-- The steps left (module comment). -/
  steps : Nat := 0
  deriving Repr, Inhabited

abbrev M := ExceptT Abrupt (StateM St)

/-- The longest slice the interpreter builds. -/
def seqLimit : Nat := 2 ^ 24

/-- `k` steps of the budget, or `outOfFuel` when fewer are left. -/
def charge (k : Nat) : M Unit := do
  let s ← get
  if k ≤ s.steps then set { s with steps := s.steps - k } else throw .outOfFuel

/-- One step. -/
def tick : M Unit := charge 1

/-- Slice elements per extra step of a slice operation (`charge`). -/
def chunk : Nat := 64

/-! ## Locals -/

/-- Every local is assigned before it is read (the frontend emits an
initialisation for every declaration; Go has no uninitialised variables). -/
def getLocal (x : Nat) : M Val := do
  match (← get).locals.lookup x with
  | some v => pure v
  | none => throw (.stuck s!"local {x} read before its declaration")

def setLocal (x : Nat) (v : Val) : M Unit :=
  modify fun s => { s with locals := (x, v) :: s.locals.filter (·.1 != x) }

def asInt : Val → M Int
  | .int z => pure z
  | _ => throw (.stuck "int expected")

def asBool : Val → M Bool
  | .bool b => pure b
  | _ => throw (.stuck "bool expected")

/-- A `[]int`: its elements, the known spare elements, whether those are all. -/
def asSlice : Val → M (List Int × List Int × Bool)
  | .slice xs sp ex => pure (xs, sp, ex)
  | _ => throw (.stuck "[]int expected")

/-! ## Operators (spec "Arithmetic operators", "Comparison operators") -/

def evalBin (op : BinOp) (a b : Val) : M Val :=
  match op, a, b with
  | .add, .int x, .int y => pure (.int (wrap (x + y)))
  | .sub, .int x, .int y => pure (.int (wrap (x - y)))
  | .mul, .int x, .int y => pure (.int (wrap (x * y)))
  | .lt, .int x, .int y => pure (.bool (decide (x < y)))
  | .le, .int x, .int y => pure (.bool (decide (x ≤ y)))
  | .gt, .int x, .int y => pure (.bool (decide (x > y)))
  | .ge, .int x, .int y => pure (.bool (decide (x ≥ y)))
  | .eq, .int x, .int y => pure (.bool (x == y))
  | .ne, .int x, .int y => pure (.bool (x != y))
  | .eq, .bool x, .bool y => pure (.bool (x == y))
  | .ne, .bool x, .bool y => pure (.bool (x != y))
  | _, _, _ => throw (.stuck "operator on operands outside the slice")

def evalUn (op : UnOp) (a : Val) : M Val :=
  match op, a with
  | .neg, .int x => pure (.int (wrap (-x)))
  | .not, .bool b => pure (.bool !b)
  | _, _ => throw (.stuck "unary operator on an operand outside the slice")

/-! ## Slices (spec "Index expressions", "Slice expressions", "Appending") -/

/-- `s[i]`: `0 ≤ i < len(s)`, else a run-time panic. -/
def index (s : Val) (i : Int) : M Val := do
  let (xs, _, _) ← asSlice s
  charge (min i.toNat xs.length / chunk)
  if h : 0 ≤ i ∧ i.toNat < xs.length then pure (.int xs[i.toNat])
  else throw (.panic "index")

/-- `s[lo:hi]`: in range iff `0 ≤ lo ≤ hi ≤ cap(s)`, else a run-time panic.
The result shares the backing array: its elements are `s`'s array from `lo`
to `hi`, and its spare elements those from `hi` on. When `hi` lies beyond the
known part of an inexact slice's array, whether it is in range is the
compiler's choice of capacity: `stuck`. -/
def sliceOf (s : Val) (lo hi : Option Int) : M Val := do
  let (xs, sp, ex) ← asSlice s
  let lo := lo.getD 0
  let hi := hi.getD xs.length
  if lo < 0 ∨ hi < lo then throw (.panic "slice")
  let arr := xs ++ sp
  charge (arr.length / chunk)
  if hi ≤ arr.length then
    pure (.slice ((arr.drop lo.toNat).take (hi.toNat - lo.toNat)) (arr.drop hi.toNat) ex)
  else if ex then throw (.panic "slice")
  else throw (.stuck "slice bound beyond the known capacity")

/-- `append(s, vs...)`: if `len(s) + len(vs) ≤ cap(s)`, the elements are
written into `s`'s backing array (its known spare elements are consumed);
otherwise a new array is allocated, whose capacity the compiler chooses
(`Value.lean`): unknown. -/
def appendTo (s : Val) (vs : List Int) : M Val := do
  let (xs, sp, ex) ← asSlice s
  let ys := xs ++ vs
  if ys.length > seqLimit then throw (.resource "slice beyond seqLimit")
  charge (ys.length / chunk)
  if vs.length ≤ sp.length then pure (.slice ys (sp.drop vs.length) ex)
  else pure (.slice ys [] false)

/-- `min(x, ...)` on `int`s (spec "Min and max"). -/
def minOf : Int → List Val → M Int
  | m, [] => pure m
  | m, v :: vs => do let x ← asInt v; minOf (if x < m then x else m) vs

/-! ## Expressions and statements -/

-- Named results start at their zero values, assigned by the frontend
-- (`Stmt.assign`) at the top of the body.
mutual

def eval (P : Program) : Nat → Expr → M Val
  | 0, _ => throw .outOfFuel
  | _ + 1, .const v => do tick; pure v
  | _ + 1, .var x => do tick; getLocal x
  | n + 1, .bin op a b => do
      tick
      let x ← eval P n a
      let y ← eval P n b
      evalBin op x y
  | n + 1, .un op a => do tick; evalUn op (← eval P n a)
  | n + 1, .and a b => do
      tick
      if ← asBool (← eval P n a) then eval P n b else pure (.bool false)
  | n + 1, .or a b => do
      tick
      if ← asBool (← eval P n a) then pure (.bool true) else eval P n b
  | n + 1, .call f args => do
      tick
      match ← callFunc P n f (← evalList P n args) with
      | [v] => pure v
      | _ => throw (.stuck s!"call of {f} in an expression does not give one value")
  | n + 1, .min es => do
      tick
      match ← evalList P n es with
      | v :: vs => pure (.int (← minOf (← asInt v) vs))
      | [] => throw (.stuck "min()")
  | n + 1, .len s => do
      tick
      let (xs, _, _) ← asSlice (← eval P n s)
      charge (xs.length / chunk)
      pure (.int xs.length)
  | n + 1, .mkSlice es => do
      tick
      let vs ← evalList P n es
      pure (.slice (← vs.mapM asInt) [] true)
  | n + 1, .index s i => do
      tick
      let v ← eval P n s
      let k ← asInt (← eval P n i)
      index v k
  | n + 1, .slice s lo hi => do
      tick
      let v ← eval P n s
      let l ← evalOpt P n lo
      let h ← evalOpt P n hi
      sliceOf v (← l.mapM asInt) (← h.mapM asInt)
  | n + 1, .append s es => do
      tick
      let v ← eval P n s
      let vs ← evalList P n es
      appendTo v (← vs.mapM asInt)
  | n + 1, .appendSpread s t => do
      tick
      let v ← eval P n s
      let (ys, _, _) ← asSlice (← eval P n t)
      appendTo v ys

def evalOpt (P : Program) : Nat → Option Expr → M (Option Val)
  | 0, _ => throw .outOfFuel
  | _ + 1, none => do tick; pure none
  | n + 1, some e => do tick; pure (some (← eval P n e))

/-- Left to right (the module comment: the frontend admits only expressions
where gc's order is indistinguishable from it). -/
def evalList (P : Program) : Nat → List Expr → M (List Val)
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => do tick; pure []
  | n + 1, e :: es => do
      tick
      let v ← eval P n e
      let vs ← evalList P n es
      pure (v :: vs)

/-- A call: a fresh frame with the parameters bound; the results of its
`return`, or none if the body ends (only a function without results may: Go
rejects a missing return at compile time). Recursion is rejected by the
frontend, so the call depth is bounded by the program. -/
def callFunc (P : Program) : Nat → String → List Val → M (List Val)
  | 0, _, _ => throw .outOfFuel
  | n + 1, f, vs => do
      tick
      match P.lookup f with
      | none => throw (.stuck s!"unknown function {f}")
      | some fn =>
          if fn.params.length != vs.length then throw (.stuck s!"arity of {f}")
          let saved := (← get).locals
          modify fun s => { s with locals := fn.params.zip vs }
          let r ← tryCatch (do exec P n fn.body; pure []) fun
            | .ret rs => pure rs
            | .brk | .cont => throw (.stuck "break or continue outside a loop")
            | a => throw a
          modify fun s => { s with locals := saved }
          pure r

def assignAll : List (Option Nat) → List Val → M Unit
  | some x :: xs, v :: vs => do setLocal x v; assignAll xs vs
  | none :: xs, _ :: vs => assignAll xs vs
  | [], [] => pure ()
  | _, _ => throw (.stuck "assignment count mismatch")

def exec (P : Program) : Nat → Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, .skip => do tick; pure ()
  | n + 1, .assign xs es => do tick; assignAll xs (← evalList P n es)
  | n + 1, .assignCall xs f args => do
      tick
      assignAll xs (← callFunc P n f (← evalList P n args))
  | n + 1, .callStmt f args => do tick; let _ ← callFunc P n f (← evalList P n args)
  | n + 1, .block ss => do tick; execList P n ss
  | n + 1, .ite c t e => do
      tick
      if ← asBool (← eval P n c) then exec P n t else exec P n e
  | n + 1, .loop c post body => do
      tick
      let go ← match c with
        | none => pure true
        | some c => asBool (← eval P n c)
      if go then
        let r ← tryCatch (do exec P n body; pure true) fun
          | .brk => pure false
          | .cont => pure true
          | a => throw a
        if r then
          exec P n post
          exec P n (.loop c post body)
  | _ + 1, .brk => do tick; throw .brk
  | _ + 1, .cont => do tick; throw .cont
  | n + 1, .ret es => do tick; throw (.ret (← evalList P n es))
  | _ + 1, .panic => do tick; throw (.panic "explicit")

def execList (P : Program) : Nat → List Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => do tick; pure ()
  | n + 1, s :: ss => do
      tick
      exec P n s
      execList P n ss

end

/-! ## Running a function

Arguments are values as the oracle builds them: an `[]int` argument is a
composite literal, so its capacity is its length (`exact`, no spare elements). -/

/-- Run `f` on `args` with `fuel` steps (the module comment): its results, or
the abrupt end. -/
def run (P : Program) (fuel : Nat) (f : String) (args : List Val) : Except Abrupt (List Val) :=
  (callFunc P fuel f args).run.run' { steps := fuel }

/-- An `[]int` argument. -/
def ints (xs : List Int) : Val := .slice xs [] true

end Go
