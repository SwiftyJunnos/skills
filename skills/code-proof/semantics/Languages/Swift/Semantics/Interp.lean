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

public import Swift.Semantics.Syntax

/-!
# The interpreter: the definition of the Swift slice's semantics

Executable and structurally recursive on fuel, like the other languages'
interpreters. Swift evaluates the operands of an operation and the arguments of a
call left to right, each fully, and only then performs the operation and its
checks (measured on the pinned compiler: `xs[5] = spin()` and `s += 1 + spin()`
do not terminate; `m + 1 + spin()` with `m = Int.max` traps), so a trap of an
operation never pre-empts the evaluation of its operands.

Outcomes: a value, or an abrupt end. `trap` is every runtime error of the slice
(overflow, division by zero, index or range out of bounds, `nil!`,
`precondition` failure: the process dies with SIGILL); the drivers render it
`EXC trap`. `stuck` is outside the slice (a value of a kind the frontend's types
exclude): a loud refusal, a divergence in the drivers if reached. `resource` is an
array beyond `maxLen`, `outOfFuel` the bound of the run.
-/

@[expose] public section

namespace Swift

inductive Abrupt where
  | brk
  | cont
  | ret (v : Val)
  | trap
  | stuck (why : String)
  | resource (why : String)
  | outOfFuel
  deriving Repr, BEq, Inhabited

abbrev Locals := List (Nat × Val)

abbrev M := ExceptT Abrupt (StateM Locals)

def trap {α} : M α := throw .trap

/-- The longest array the slice builds (the drivers drop `RESOURCE` only against
an oracle value or a timeout). -/
def maxLen : Nat := 1048576

def getLocal (x : Nat) : M Val := do
  match (← get).lookup x with
  | some v => pure v
  | none => throw (.stuck s!"read of unassigned local {x}")

def setLocal (x : Nat) (v : Val) : M Unit :=
  modify fun s => (x, v) :: s.filter (·.1 != x)

def checkLen (xs : List Int) : M (List Int) :=
  if xs.length > maxLen then throw (.resource "array beyond maxLen") else pure xs

def asInt : Val → M Int
  | .int z => pure z
  | _ => throw (.stuck "Int expected")

def asBool : Val → M Bool
  | .bool b => pure b
  | _ => throw (.stuck "Bool expected")

def asArr : Val → M (List Int)
  | .arr xs => pure xs
  | _ => throw (.stuck "[Int] expected")

/-- An array or a slice as (startIndex, elements). -/
def asSeq : Val → M (Int × List Int)
  | .arr xs => pure (0, xs)
  | .slice s xs => pure (s, xs)
  | _ => throw (.stuck "[Int] or ArraySlice<Int> expected")

/-- A trapping `Int` result. -/
def checked (z : Int) : M Val := if inRange z then pure (.int z) else trap

def evalBin (op : BinOp) (a b : Val) : M Val := do
  let x ← asInt a
  let y ← asInt b
  match op with
  | .add => checked (x + y)
  | .sub => checked (x - y)
  | .mul => checked (x * y)
  -- truncating division; `/ 0`, `% 0`, `Int.min / -1`, `Int.min % -1` trap
  | .div => if y == 0 then trap else checked (x.tdiv y)
  | .rem => if y == 0 then trap else if x == intMin ∧ y == -1 then trap else pure (.int (x.tmod y))
  | .wadd => pure (.int (wrap64 (x + y)))
  | .wsub => pure (.int (wrap64 (x - y)))
  | .wmul => pure (.int (wrap64 (x * y)))
  | .lt => pure (.bool (decide (x < y)))
  | .le => pure (.bool (decide (x ≤ y)))
  | .gt => pure (.bool (decide (x > y)))
  | .ge => pure (.bool (decide (x ≥ y)))

/-- `==` of two values of one type of the slice. -/
def valEq : Val → Val → M Bool
  | .int x, .int y => pure (x == y)
  | .bool x, .bool y => pure (x == y)
  | .none, .none => pure true
  | .none, .some _ | .some _, .none => pure false
  | .some a, .some b => valEq a b
  | .arr xs, .arr ys => pure (xs == ys)
  | _, _ => throw (.stuck "== on values outside the slice")

/-- `s[i]`: valid indices are `start ..< start + count`. -/
def seqIndex (s : Int × List Int) (i : Int) : M Int :=
  let (st, xs) := s
  if st ≤ i ∧ i < st + xs.length then pure (xs.getD (i - st).toNat 0) else trap

/-- `s[lo..<hi]`: `lo..<hi` traps unless `lo <= hi` ("Range requires lowerBound <=
upperBound"), then traps unless `start <= lo` and `hi <= start + count`; the
slice keeps the base's indices. -/
def seqSub (s : Int × List Int) (lo hi : Int) : M Val :=
  let (st, xs) := s
  if lo > hi then trap
  else if lo < st ∨ hi > st + xs.length then trap
  else pure (.slice lo ((xs.drop (lo - st).toNat).take (hi - lo).toNat))

/-- Run a loop body: `false` on `break`, `true` on `continue` or normal end. (Outside
the mutual block, so every recursive call there is structural on fuel and the
kernel can evaluate the interpreter.) -/
def runBody (m : M Unit) : M Bool :=
  tryCatch (do m; pure true) fun
    | .brk => pure false
    | .cont => pure true
    | a => throw a

mutual

def eval (P : Program) : Nat → Expr → M Val
  | 0, _ => throw .outOfFuel
  | _ + 1, .lit v => pure v
  | _ + 1, .var x => getLocal x
  | n + 1, .bin op a b => do
      let x ← eval P n a
      let y ← eval P n b
      evalBin op x y
  | n + 1, .eq isEq a b => do
      let x ← eval P n a
      let y ← eval P n b
      let r ← valEq x y
      pure (.bool (if isEq then r else !r))
  | n + 1, .neg a => do checked (-(← asInt (← eval P n a)))
  | n + 1, .not a => do pure (.bool !(← asBool (← eval P n a)))
  | n + 1, .and a b => do
      if ← asBool (← eval P n a) then eval P n b else pure (.bool false)
  | n + 1, .or a b => do
      if ← asBool (← eval P n a) then pure (.bool true) else eval P n b
  | n + 1, .some a => do pure (.some (← eval P n a))
  | n + 1, .force a => do
      match ← eval P n a with
      | .some v => pure v
      | .none => trap
      | _ => throw (.stuck "! on a non-optional")
  | n + 1, .coalesce a b => do
      match ← eval P n a with
      | .some v => pure v
      | .none => eval P n b
      | _ => throw (.stuck "?? on a non-optional")
  | n + 1, .cond c a b => do
      if ← asBool (← eval P n c) then eval P n a else eval P n b
  | n + 1, .arr es => do
      let vs ← evalList P n es
      pure (.arr (← checkLen (← vs.mapM asInt)))
  | n + 1, .tup es => do pure (.tup (← evalList P n es))
  | n + 1, .proj a i => do
      match ← eval P n a with
      | .tup vs => match vs[i]? with
        | some v => pure v
        | none => throw (.stuck "tuple index out of range")
      | _ => throw (.stuck "tuple expected")
  | n + 1, .count a => do pure (.int (← asSeq (← eval P n a)).2.length)
  | n + 1, .isEmpty a => do pure (.bool (← asSeq (← eval P n a)).2.isEmpty)
  | n + 1, .startIndex a => do pure (.int (← asSeq (← eval P n a)).1)
  | n + 1, .endIndex a => do
      let (s, xs) ← asSeq (← eval P n a)
      pure (.int (s + xs.length))
  | n + 1, .index a i => do
      let s ← asSeq (← eval P n a)
      let k ← asInt (← eval P n i)
      pure (.int (← seqIndex s k))
  | n + 1, .sub a lo hi => do
      let s ← asSeq (← eval P n a)
      let l ← asInt (← eval P n lo)
      let h ← asInt (← eval P n hi)
      seqSub s l h
  | n + 1, .toArray a => do pure (.arr (← asSeq (← eval P n a)).2)
  | n + 1, .concat a b => do
      let xs ← asArr (← eval P n a)
      let ys ← asArr (← eval P n b)
      pure (.arr (← checkLen (xs ++ ys)))
  | n + 1, .min a b => do
      let x ← asInt (← eval P n a)
      let y ← asInt (← eval P n b)
      -- `min(x, y)` is `y < x ? y : x`
      pure (.int (if y < x then y else x))
  | n + 1, .max a b => do
      let x ← asInt (← eval P n a)
      let y ← asInt (← eval P n b)
      -- `max(x, y)` is `y >= x ? y : x`
      pure (.int (if y ≥ x then y else x))
  | n + 1, .call f args => do
      let vs ← evalList P n args
      callFunc P n f vs

def evalList (P : Program) : Nat → List Expr → M (List Val)
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure []
  | n + 1, e :: es => do
      let v ← eval P n e
      let vs ← evalList P n es
      pure (v :: vs)

/-- A call: the callee's own locals; a body that ends without `return` returns
`()`. -/
def callFunc (P : Program) : Nat → String → List Val → M Val
  | 0, _, _ => throw .outOfFuel
  | n + 1, f, vs => do
      match P.lookup f with
      | none => throw (.stuck s!"unknown function {f}")
      | some fn =>
          if fn.params.length != vs.length then throw (.stuck s!"arity of {f}") else
          let saved ← get
          set (fn.params.zip vs |>.map fun ((x, _), v) => (x, v))
          let r ← tryCatch (do exec P n fn.body; pure Val.unit) fun
            | .ret v => pure v
            | .brk | .cont => throw (.stuck "break or continue outside a loop")
            | a => throw a
          set saved
          pure r

/-- The conditions of an `if`/`while`, in order: false at the first false one. -/
def conds (P : Program) : Nat → List Cond → M Bool
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure true
  | n + 1, .bool e :: cs => do
      if ← asBool (← eval P n e) then conds P n cs else pure false
  | n + 1, .bind x e :: cs => do
      match ← eval P n e with
      | .some v => setLocal x v; conds P n cs
      | .none => pure false
      | _ => throw (.stuck "optional binding of a non-optional")

def exec (P : Program) : Nat → Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, .skip => pure ()
  | n + 1, .expr e => do let _ ← eval P n e
  | n + 1, .assign x e => do setLocal x (← eval P n e)
  | n + 1, .block ss => execList P n ss
  | n + 1, .ite cs t e => do
      if ← conds P n cs then exec P n t else exec P n e
  | n + 1, .while cs b => do
      if ← conds P n cs then
        if ← runBody (exec P n b) then exec P n (.while cs b)
  | n + 1, .repeatWhile b c => do
      if ← runBody (exec P n b) then
        if ← asBool (← eval P n c) then exec P n (.repeatWhile b c)
  | n + 1, .forRange x lo hi closed b => do
      let l ← asInt (← eval P n lo)
      let h ← asInt (← eval P n hi)
      if l > h then trap
      forInts P n x l (if closed then h + 1 else h) b
  | n + 1, .forEach x seq b => do
      let (_, xs) ← asSeq (← eval P n seq)
      forList P n x xs b
  | _ + 1, .brk => throw .brk
  | _ + 1, .cont => throw .cont
  | _ + 1, .ret none => throw (.ret .unit)
  | n + 1, .ret (some e) => do throw (.ret (← eval P n e))
  | _ + 1, .trap => trap
  | n + 1, .setIndex x i e op => do
      let k ← asInt (← eval P n i)
      let v ← eval P n e
      let xs ← asArr (← getLocal x)
      let old ← seqIndex (0, xs) k
      let new ← match op with
        | none => asInt v
        | some o => do asInt (← evalBin o (.int old) v)
      setLocal x (.arr (xs.set k.toNat new))
  | n + 1, .append x e => do
      let v ← asInt (← eval P n e)
      let xs ← asArr (← getLocal x)
      setLocal x (.arr (← checkLen (xs ++ [v])))
  | n + 1, .appendAll x e => do
      let ys ← asArr (← eval P n e)
      let xs ← asArr (← getLocal x)
      setLocal x (.arr (← checkLen (xs ++ ys)))

def execList (P : Program) : Nat → List Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure ()
  | n + 1, s :: ss => do
      exec P n s
      execList P n ss

/-- `for x in i ..< e`: each `x` in turn (structural on fuel). -/
def forInts (P : Program) : Nat → Nat → Int → Int → Stmt → M Unit
  | 0, _, _, _, _ => throw .outOfFuel
  | n + 1, x, i, e, b => do
      if i < e then
        setLocal x (.int i)
        if ← runBody (exec P n b) then forInts P n x (i + 1) e b

def forList (P : Program) : Nat → Nat → List Int → Stmt → M Unit
  | 0, _, _, _ => throw .outOfFuel
  | _ + 1, _, [], _ => pure ()
  | n + 1, x, v :: vs, b => do
      setLocal x (.int v)
      if ← runBody (exec P n b) then forList P n x vs b

end

/-! ## Running a function on case arguments -/

/-- A case argument: integers, booleans, `null` (`nil`), lists of integers. -/
inductive Arg where
  | int (z : Int)
  | bool (b : Bool)
  | null
  | list (zs : List Int)
  deriving Repr, Inhabited

def argOf : Ty → Arg → Except Abrupt Val
  | .int, .int z => if inRange z then .ok (.int z) else .error (.stuck "Int argument out of range")
  | .nint, .int z => if inRange z then .ok (.some (.int z)) else .error (.stuck "Int argument out of range")
  | .nint, .null => .ok .none
  | .bool, .bool b => .ok (.bool b)
  | .arr, .list zs => if zs.all inRange then .ok (.arr zs) else .error (.stuck "array element out of range")
  | _, _ => .error (.stuck "argument does not match the parameter type")

def run (P : Program) (fuel : Nat) (f : String) (args : List Arg) : Except Abrupt Val :=
  match P.lookup f with
  | none => .error (.stuck s!"unknown function {f}")
  | some fn =>
      if fn.params.length != args.length then .error (.stuck s!"arity of {f}") else
      match (fn.params.zip args).mapM (fun ((_, ty), a) => argOf ty a) with
      | .error e => .error e
      | .ok vs => ((callFunc P fuel f vs).run.run' [])

end Swift
