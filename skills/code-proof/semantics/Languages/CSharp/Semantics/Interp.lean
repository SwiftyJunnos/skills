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

public import CSharp.Semantics.Syntax

/-!
# The interpreter: the definition of the C# slice's semantics

Executable and structurally recursive on fuel, like `Core/Interp.lean` and
`Languages/Python/Semantics/Interp.lean`. Deterministic.

Outcomes: the method's result (`none` for `void`), or an abrupt end. A thrown
exception is `exc cls` with the runtime class name the pinned .NET reports
(`e.GetType().Name`); its message is not modelled. `stuck` is outside the slice
(a divergence whenever it is reached; the frontend's type discipline makes it
unreachable from accepted programs); `outOfFuel` bounds the run; `resource` is
a list longer than `seqLimit` (the drivers discard it against a value or an
`OutOfMemoryException`).

Evaluation order: strictly left to right, operands before the operation, a
receiver before the arguments, every argument before the call (C# spec §12.4.1
"Function members", §12.6.2.2 "Run-time evaluation of argument lists"; the
compiler and JIT preserve it). An indexer store `l[i] = v` evaluates `l`, `i`,
`v`, then checks the index (§12.21.2).

Each rule cites the C# specification (ECMA-334 7th edition / the C# 14 draft,
"spec") or the .NET 10 `List<T>` source (`src/libraries/System.Private.CoreLib/
src/System/Collections/Generic/List.cs` at dotnet/runtime v10.0.12).
-/

@[expose] public section

namespace CSharp

inductive Abrupt where
  | brk
  | cont
  | ret (v : Option Val)
  /-- An exception of runtime class `cls` in flight. -/
  | exc (cls : String)
  | stuck (why : String)
  /-- A list longer than `seqLimit`: .NET's outcome depends on the machine's
  memory (a result or an `OutOfMemoryException`). -/
  | resource (why : String)
  | outOfFuel
  deriving Repr, BEq, Inhabited

structure St where
  locals : List (Nat × Val) := []
  heap : Heap := []
  deriving Repr, Inhabited

abbrev M := ExceptT Abrupt (StateM St)

/-- The longest list the interpreter builds. -/
def seqLimit : Nat := 2 ^ 24

def throwExc {α} (cls : String) : M α := throw (.exc cls)

/-! ## Locals and the heap -/

/-- C#'s definite assignment (spec §9.4) guarantees every local is assigned
before it is read. -/
def getLocal (x : Nat) : M Val := do
  match (← get).locals.lookup x with
  | some v => pure v
  | none => throw (.stuck s!"local {x} read before its assignment")

def setLocal (x : Nat) (v : Val) : M Unit :=
  modify fun s => { s with locals := (x, v) :: s.locals.filter (·.1 != x) }

def alloc (xs : List Int) : M Val := do
  if xs.length > seqLimit then throw (.resource "list beyond seqLimit")
  let s ← get
  set { s with heap := s.heap ++ [xs] }
  pure (.ref s.heap.length)

def load (a : Nat) : M (List Int) := do
  match (← get).heap[a]? with
  | some xs => pure xs
  | none => throw (.stuck "dangling reference")

def store (a : Nat) (xs : List Int) : M Unit := do
  if xs.length > seqLimit then throw (.resource "list beyond seqLimit")
  modify fun s => { s with heap := s.heap.set a xs }

def asInt : Val → M Int
  | .int z => pure z
  | _ => throw (.stuck "integer expected")

def asBool : Val → M Bool
  | .bool b => pure b
  | _ => throw (.stuck "bool expected")

def asRef : Val → M Nat
  | .ref a => pure a
  | _ => throw (.stuck "List<long> expected")

/-! ## Operators (spec §12.10 "Arithmetic operators", §12.12 "Relational and
type-testing operators") -/

def arith (w : Width) (op : BinOp) (x y : Int) : M Val :=
  match op with
  | .add => pure (.int (wrap w (x + y)))
  | .sub => pure (.int (wrap w (x - y)))
  | .mul => pure (.int (wrap w (x * y)))
  | .lt => pure (.bool (decide (x < y)))
  | .le => pure (.bool (decide (x ≤ y)))
  | .gt => pure (.bool (decide (x > y)))
  | .ge => pure (.bool (decide (x ≥ y)))
  | .eq => pure (.bool (x == y))
  | .ne => pure (.bool (x != y))

def evalBin (w : Width) (op : BinOp) (a b : Val) : M Val :=
  match op, a, b with
  | op, .int x, .int y => arith w op x y
  | .eq, .bool x, .bool y => pure (.bool (x == y))
  | .ne, .bool x, .bool y => pure (.bool (x != y))
  | _, _, _ => throw (.stuck "operator on operands outside the slice")

/-- Lifted operators (spec §12.4.8): arithmetic gives null if an operand is
null; `< <= > >=` give false; `==` is true iff both are null or both equal;
`!=` its negation. -/
def evalLifted (w : Width) (op : BinOp) (a b : Val) : M Val :=
  match a, b with
  | .int x, .int y => arith w op x y
  | .null, .int _ | .int _, .null | .null, .null =>
      match op with
      | .add | .sub | .mul => pure .null
      | .lt | .le | .gt | .ge => pure (.bool false)
      | .eq => pure (.bool (a == b))
      | .ne => pure (.bool (a != b))
  | _, _ => throw (.stuck "lifted operator on operands outside the slice")

/-- Numeric and nullable conversions (spec §10.2.6, §10.3.2, §10.6.1):
unwrapping a null nullable throws `InvalidOperationException`
(`Nullable<T>.Value`); an unchecked narrowing to `int` keeps the low 32 bits. -/
def convert (unwrap narrow : Bool) : Val → M Val
  | .null => if unwrap then throwExc "InvalidOperationException" else pure .null
  | .int z => pure (.int (if narrow then wrap .i32 z else z))
  | _ => throw (.stuck "conversion of a value outside the slice")

/-! ## `List<long>` (List.cs) -/

/-- `this[index]`: `(uint)index >= (uint)_size` throws
`ArgumentOutOfRangeException`. -/
def getAt (xs : List Int) (i : Int) : M Val :=
  if h : 0 ≤ i ∧ i.toNat < xs.length then pure (.int xs[i.toNat])
  else throwExc "ArgumentOutOfRangeException"

/-- `GetRange(index, count)`: `index < 0` or `count < 0` throws
`ArgumentOutOfRangeException`; `_size - index < count` throws
`ArgumentException`; otherwise a NEW list with a copy of the elements. -/
def getRange (xs : List Int) (i n : Int) : M (List Int) :=
  if i < 0 ∨ n < 0 then throwExc "ArgumentOutOfRangeException"
  else if (xs.length : Int) - i < n then throwExc "ArgumentException"
  else pure ((xs.drop i.toNat).take n.toNat)

/-- `Math.Min`/`Math.Max` on integers (both of one type). -/
def minMax (isMin : Bool) (x y : Int) : Int :=
  if isMin then (if x ≤ y then x else y) else (if x ≥ y then x else y)

/-! ## Expressions and statements -/

mutual

def eval (P : Program) : Nat → Expr → M Val
  | 0, _ => throw .outOfFuel
  | _ + 1, .const v => pure v
  | _ + 1, .var x => getLocal x
  | n + 1, .bin w op a b => do
      let x ← eval P n a
      let y ← eval P n b
      evalBin w op x y
  | n + 1, .lifted w op a b => do
      let x ← eval P n a
      let y ← eval P n b
      evalLifted w op x y
  | n + 1, .neg w a => do pure (.int (wrap w (-(← asInt (← eval P n a)))))
  | n + 1, .liftedNeg w a => do
      match ← eval P n a with
      | .null => pure .null
      | v => pure (.int (wrap w (-(← asInt v))))
  | n + 1, .not a => do pure (.bool !(← asBool (← eval P n a)))
  | n + 1, .and a b => do
      if ← asBool (← eval P n a) then eval P n b else pure (.bool false)
  | n + 1, .or a b => do
      if ← asBool (← eval P n a) then pure (.bool true) else eval P n b
  | n + 1, .cond c a b => do
      if ← asBool (← eval P n c) then eval P n a else eval P n b
  | n + 1, .conv u w a => do convert u w (← eval P n a)
  | n + 1, .hasValue a => do
      match ← eval P n a with
      | .null => pure (.bool false)
      | .int _ => pure (.bool true)
      | _ => throw (.stuck "HasValue of a value outside the slice")
  | n + 1, .coalesce a b => do
      match ← eval P n a with
      | .null => eval P n b
      | v => pure v
  | n + 1, .call f args => do
      match ← callFunc P n f (← evalList P n args) with
      | some v => pure v
      | none => throw (.stuck s!"void method {f} used as a value")
  | n + 1, .minMax m a b => do
      let x ← asInt (← eval P n a)
      let y ← asInt (← eval P n b)
      pure (.int (minMax m x y))
  | n + 1, .newList es => do
      let vs ← evalList P n es
      alloc (← vs.mapM asInt)
  | n + 1, .count l => do
      pure (.int (← load (← asRef (← eval P n l))).length)
  | n + 1, .index l i => do
      let a ← asRef (← eval P n l)
      let k ← asInt (← eval P n i)
      getAt (← load a) k
  | n + 1, .getRange l i c => do
      let a ← asRef (← eval P n l)
      let i ← asInt (← eval P n i)
      let c ← asInt (← eval P n c)
      alloc (← getRange (← load a) i c)
  | n + 1, .add l v => do
      let a ← asRef (← eval P n l)
      let x ← asInt (← eval P n v)
      store a ((← load a) ++ [x])
      pure .null
  | n + 1, .addRange l s => do
      -- `AddRange` reads the source before it writes (List.cs: `CopyTo` of the
      -- collection into the grown array), so `l.AddRange(l)` doubles `l`.
      let a ← asRef (← eval P n l)
      let b ← asRef (← eval P n s)
      let ys ← load b
      store a ((← load a) ++ ys)
      pure .null
  | n + 1, .setIndex l i v => do
      let a ← asRef (← eval P n l)
      let k ← asInt (← eval P n i)
      let x ← asInt (← eval P n v)
      let xs ← load a
      if 0 ≤ k ∧ k.toNat < xs.length then
        store a (xs.set k.toNat x)
        pure .null
      else throwExc "ArgumentOutOfRangeException"
  | n + 1, .refEq eq a b => do
      let x ← asRef (← eval P n a)
      let y ← asRef (← eval P n b)
      pure (.bool ((x == y) == eq))
  | n + 1, .tuple es => do pure (.tuple (← evalList P n es))
  | n + 1, .field k t => do
      match ← eval P n t with
      | .tuple vs =>
          match vs[k]? with
          | some v => pure v
          | none => throw (.stuck "tuple element out of range")
      | _ => throw (.stuck "tuple expected")

def evalList (P : Program) : Nat → List Expr → M (List Val)
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure []
  | n + 1, e :: es => do
      let v ← eval P n e
      let vs ← evalList P n es
      pure (v :: vs)

/-- A call: a fresh frame with the parameters bound (by value: a list argument
is the reference); the value of its `return`, or none when a `void` method
ends. Recursion is rejected by the frontend, so the call depth is bounded by
the program. -/
def callFunc (P : Program) : Nat → String → List Val → M (Option Val)
  | 0, _, _ => throw .outOfFuel
  | n + 1, f, vs => do
      match P.lookup f with
      | none => throw (.stuck s!"unknown method {f}")
      | some fn =>
          if fn.params.length != vs.length then throw (.stuck s!"arity of {f}")
          let saved := (← get).locals
          modify fun s => { s with locals := (fn.params.map (·.1)).zip vs }
          let r ← tryCatch (do exec P n fn.body; pure none) fun
            | .ret v => pure v
            | .brk | .cont => throw (.stuck "break or continue outside a loop")
            | a => throw a
          modify fun s => { s with locals := saved }
          pure r

def assignAll : List (Option Nat) → List Val → M Unit
  | some x :: xs, v :: vs => do setLocal x v; assignAll xs vs
  | none :: xs, _ :: vs => assignAll xs vs
  | [], [] => pure ()
  | _, _ => throw (.stuck "deconstruction count mismatch")

def exec (P : Program) : Nat → Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, .skip => pure ()
  | n + 1, .assign x e => do setLocal x (← eval P n e)
  | n + 1, .deconstruct xs e => do
      match ← eval P n e with
      | .tuple vs => assignAll xs vs
      | _ => throw (.stuck "deconstruction of a non-tuple")
  | n + 1, .expr e => do
      match e with
      | .call f args => do let _ ← callFunc P n f (← evalList P n args)
      | e => do let _ ← eval P n e
  | n + 1, .block ss => execList P n ss
  | n + 1, .ite c t e => do
      if ← asBool (← eval P n c) then exec P n t else exec P n e
  | n + 1, .loop c post body => do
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
  | n + 1, .doLoop body c => do
      let r ← tryCatch (do exec P n body; pure true) fun
        | .brk => pure false
        | .cont => pure true
        | a => throw a
      if r then
        if ← asBool (← eval P n c) then exec P n (.doLoop body c)
  | _ + 1, .brk => throw .brk
  | _ + 1, .cont => throw .cont
  | _ + 1, .ret none => throw (.ret none)
  | n + 1, .ret (some e) => do throw (.ret (some (← eval P n e)))
  | _ + 1, .throw cls => throwExc cls

def execList (P : Program) : Nat → List Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure ()
  | n + 1, s :: ss => do
      exec P n s
      execList P n ss

end

/-! ## Running a method

Arguments arrive heap-free (`Out`, as the oracle's harness builds them from
JSON: every list argument a new `List<long>`), checked against the parameter
types; the result is read back from the heap. -/

def Ty.admits : Ty → Out → Bool
  | .int, .int z => decide (Width.i32.min ≤ z ∧ z ≤ Width.i32.max)
  | .long, .int z => decide (Width.i64.min ≤ z ∧ z ≤ Width.i64.max)
  | .bool, .bool _ => true
  | .nint, .null => true
  | .nint, .int z => decide (Width.i32.min ≤ z ∧ z ≤ Width.i32.max)
  | .nlong, .null => true
  | .nlong, .int z => decide (Width.i64.min ≤ z ∧ z ≤ Width.i64.max)
  | .list, .list xs => xs.all fun z => decide (Width.i64.min ≤ z ∧ z ≤ Width.i64.max)
  | _, _ => false

def inject : Out → M Val
  | .int z => pure (.int z)
  | .bool b => pure (.bool b)
  | .null => pure .null
  | .list xs => alloc xs
  | .tuple _ => throw (.stuck "tuple argument")

/-- The heap-free form of a result. Fuel bounds the nesting of tuples. -/
def readOut (h : Heap) : Nat → Val → Except Abrupt Out
  | 0, _ => .error .outOfFuel
  | _ + 1, .int z => .ok (.int z)
  | _ + 1, .bool b => .ok (.bool b)
  | _ + 1, .null => .ok .null
  | _ + 1, .ref a => match h[a]? with
      | some xs => .ok (.list xs)
      | none => .error (.stuck "dangling reference")
  | n + 1, .tuple vs => do .ok (.tuple (← vs.mapM (readOut h n)))

/-- Run `f` on `args` with `fuel`: its result (`none` for `void`), or the
abrupt end. -/
def run (P : Program) (fuel : Nat) (f : String) (args : List Out) : Except Abrupt (Option Out) :=
  let go : M (Option Val) := do
    match P.lookup f with
    | none => throw (.stuck s!"unknown method {f}")
    | some fn =>
        if fn.params.length != args.length ∨
            !(fn.params.zip args).all (fun (p, a) => p.2.admits a) then
          throw (.stuck s!"arguments outside the parameter types of {f}")
        callFunc P fuel f (← args.mapM inject)
  match go.run.run {} with
  | (.ok none, _) => .ok none
  | (.ok (some v), s) => (readOut s.heap fuel v).map some
  | (.error a, _) => .error a

end CSharp
