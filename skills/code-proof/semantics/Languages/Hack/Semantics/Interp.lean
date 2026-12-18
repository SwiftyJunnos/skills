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

public import Hack.Semantics.Syntax

/-!
# The interpreter: the definition of the Hack slice's semantics

Executable and structurally recursive on fuel, like `Core/Interp.lean` and
`Languages/Python/Semantics/Interp.lean`. Deterministic.

Outcomes: the function's result (`null` when it ends without a value), or an
abrupt end. A thrown exception is `exc cls` with the class name the pinned HHVM
reports (`get_class`); its message is not modelled. `stuck` is outside the slice
(a divergence whenever reached; the frontend's type and shape checks make it
unreachable from accepted programs); `outOfFuel` bounds the run; `resource` is a
vec longer than `seqLimit` (dropped against an oracle value or fatal error).

`run` takes two bounds. `fuel` is the structural recursion bound (a loop's
iterations, the nesting of statements, expressions and calls). `steps` is a
work budget in the state, so that the whole run's work is bounded, not only
its depth: every `eval`, `exec` and call takes a step (`tick`), and every
operation linear in the size of its data takes steps in proportion to that
size, charged before it runs: a list operation of core Lean (a local's
lookup, a vec's construction, copy, slice, index, count, the name comparisons
of a call's lookup) a step per 32 cells (`tickData`); a walk that runs this
file's code per element (`===`, a call's argument and result type checks, a
local's update, a call's lookup by name) a step per element (`tickWalk`,
`chargeVal`, the latter node by node, so a value larger than the budget stops
at the budget). Either bound exhausted is `outOfFuel`, whatever the shape of
the program (nested loops, a tree of calls).

Evaluation order (measured on the pinned HHVM, `Tests/Interp.lean`): strictly
left to right, operands before the operation, every argument before the call;
`$v[i] = e` evaluates `i`, then `e`, then checks the bounds; `Vec\slice` checks
its length before its offset.

The HSL functions follow the source of `hphp/hsl/src` at the suite commit
(`oracle.toml`): `Vec\slice` is `invariant($length === null || $length >= 0)`,
then `_Private\validate_offset_lower_bound` (a negative offset counts from the
end; still negative: `invariant` fails), then `array_slice`; a failed
`invariant` throws `HH\InvariantException`.
-/

@[expose] public section

namespace Hack

inductive Abrupt where
  | brk
  | cont
  | ret (v : Option Val)
  /-- An exception of class `cls` in flight. -/
  | exc (cls : String)
  | stuck (why : String)
  /-- A vec longer than `seqLimit`: HHVM's outcome depends on its memory limit. -/
  | resource (why : String)
  | outOfFuel
  deriving Repr, Inhabited

abbrev Locals := List (Nat × Val)

/-- The current frame's locals and the steps left of the run's budget. -/
structure St where
  locals : Locals
  steps : Nat
  deriving Inhabited

abbrev M := ExceptT Abrupt (StateM St)

/-- The longest vec the interpreter builds. -/
def seqLimit : Nat := 2 ^ 24

def throwExc {α} (cls : String) : M α := throw (.exc cls)

/-- Take `k` steps of the budget; `outOfFuel` when fewer are left. -/
def tick (k : Nat) : M Unit := do
  let s ← get
  if s.steps < k then throw .outOfFuel
  set { s with steps := s.steps - k }

/-- Charge a list operation of core Lean over `k` cells (a lookup, a copy, an
append, `take`, `drop`, `set`, `length`; compiled code: about 6·10⁷ cells/s
against 1.2·10⁶ interpreted steps/s, measured with `#eval`): a step per 32
cells, and one. -/
def tickData (k : Nat) : M Unit := tick (k / 32 + 1)

/-- Charge a walk that runs this file's own code per element (`===`, a type
check, `Val.size`, a `filter` or `find?` with a closure of this file;
interpreted under `#eval`): a step per element, and one. -/
def tickWalk (k : Nat) : M Unit := tick (k + 1)

mutual
/-- Charge `k` steps per node of a value before a walk over it (`===`, a type
check), node by node: a value larger than the budget left (a tuple can hold
the same long vec many times, shared) stops at the budget, not after a full
walk. -/
def chargeVal (k : Nat) : Val → M Unit
  | .vec vs => do tick k; chargeList k vs
  | _ => tick k
def chargeList (k : Nat) : List Val → M Unit
  | [] => pure ()
  | v :: vs => do chargeVal k v; chargeList k vs
end


def getLocal (x : Nat) : M Val := do
  let s ← get
  tickData s.locals.length
  match s.locals.lookup x with
  | some v => pure v
  | none => throw (.stuck s!"local {x} read before its assignment")

def setLocal (x : Nat) (v : Val) : M Unit := do
  tickWalk (← get).locals.length
  modify fun s => { s with locals := (x, v) :: s.locals.filter (·.1 != x) }

def asInt : Val → M Int
  | .int z => pure z
  | _ => throw (.stuck "int expected")

def asBool : Val → M Bool
  | .bool b => pure b
  | _ => throw (.stuck "bool expected")

/-- A vec's elements; the caller walks them, so their count is charged. -/
def asVec : Val → M (List Val)
  | .vec vs => do tickData vs.length; pure vs
  | _ => throw (.stuck "vec expected")

def mkVec (vs : List Val) : M Val := do
  if vs.length > seqLimit then throw (.resource "vec beyond seqLimit")
  tickData vs.length
  pure (.vec vs)

/-! ## Operators -/

def evalBin (op : BinOp) (a b : Val) : M Val :=
  match op with
  | .eq => do chargeVal 1 a; chargeVal 1 b; pure (.bool (a == b))
  | .ne => do chargeVal 1 a; chargeVal 1 b; pure (.bool !(a == b))
  | op => do
      let x ← asInt a
      let y ← asInt b
      match op with
      | .add => pure (.int (wrap (x + y)))
      | .sub => pure (.int (wrap (x - y)))
      | .lt => pure (.bool (decide (x < y)))
      | .le => pure (.bool (decide (x ≤ y)))
      | .gt => pure (.bool (decide (x > y)))
      | .ge => pure (.bool (decide (x ≥ y)))
      | .eq | .ne => throw (.stuck "unreachable")

/-! ## vec operations -/

/-- `$v[i]`: `OutOfBoundsException` unless `0 ≤ i < count`. -/
def getAt (vs : List Val) (i : Int) : M Val :=
  if h : 0 ≤ i ∧ i.toNat < vs.length then pure vs[i.toNat]
  else throwExc "OutOfBoundsException"

/-- `Vec\slice($v, $off, $len)` (HSL `vec/select.php`). -/
def slice (vs : List Val) (off : Int) (len : Option Int) : M (List Val) := do
  if let some n := len then
    if n < 0 then throwExc "HH\\InvariantException"
  let off := if off < 0 then off + vs.length else off
  if off < 0 then throwExc "HH\\InvariantException"
  let rest := vs.drop off.toNat
  pure (match len with
    | some n => rest.take n.toNat
    | none => rest)

def minList : Int → List Int → Int
  | m, [] => m
  | m, x :: xs => minList (if x < m then x else m) xs

/-! ## Expressions and statements -/

mutual

def eval (P : Program) : Nat → Expr → M Val
  | 0, _ => throw .outOfFuel
  | n + 1, e => do
    tick 1
    match e with
    | .const v => pure v
    | .var x => getLocal x
    | .bin op a b => do
        let x ← eval P n a
        let y ← eval P n b
        evalBin op x y
    | .neg a => do pure (.int (wrap (-(← asInt (← eval P n a)))))
    | .not a => do pure (.bool !(← asBool (← eval P n a)))
    | .and a b => do
        if ← asBool (← eval P n a) then eval P n b else pure (.bool false)
    | .or a b => do
        if ← asBool (← eval P n a) then pure (.bool true) else eval P n b
    | .cond c a b => do
        if ← asBool (← eval P n c) then eval P n a else eval P n b
    | .call f args => do
        let vs ← evalList P n args
        match ← callFunc P n f vs with
        | some v => pure v
        | none => pure .null
    | .vec es => do mkVec (← evalList P n es)
    | .index a i => do
        let vs ← asVec (← eval P n a)
        let k ← asInt (← eval P n i)
        getAt vs k
    | .count a => do pure (.int (← asVec (← eval P n a)).length)
    | .slice a off len => do
        let vs ← asVec (← eval P n a)
        let o ← asInt (← eval P n off)
        let l ← match len with
          | none => pure none
          | some e => do
              match ← eval P n e with
              | .null => pure none
              | v => pure (some (← asInt v))
        mkVec (← slice vs o l)
    | .concat es => do
        let vss ← evalList P n es
        let parts ← vss.mapM asVec
        -- `mkVec`'s bound, checked before the list is built (same outcome).
        if (parts.map List.length).sum > seqLimit then throw (.resource "vec beyond seqLimit")
        mkVec parts.flatten
    | .min es => do
        let vs ← evalList P n es
        match ← vs.mapM asInt with
        | x :: xs => pure (.int (minList x xs))
        | [] => throw (.stuck "min of nothing")

def evalList (P : Program) : Nat → List Expr → M (List Val)
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure []
  | n + 1, e :: es => do
      tick 1
      let v ← eval P n e
      let vs ← evalList P n es
      pure (v :: vs)

/-- A call: a fresh frame with the parameters bound (by value: a vec is
copied); the value of its `return`, or none when it ends. Recursion is rejected
by the frontend, so the call depth is bounded by the program. -/
def callFunc (P : Program) : Nat → String → List Val → M (Option Val)
  | 0, _, _ => throw .outOfFuel
  | n + 1, f, vs => do
      tick 1
      tickWalk P.funcs.length
      tickData (P.funcs.length * f.length)
      chargeList 2 vs
      match P.lookup f with
      | none => throw (.stuck s!"unknown function {f}")
      | some fn =>
          if fn.params.length != vs.length ∨
              !(fn.params.zip vs).all (fun (p, a) => p.2.admits a) then
            throw (.stuck s!"arguments outside the parameter types of {f}")
          let saved := (← get).locals
          modify fun s => { s with locals := (fn.params.map (·.1)).zip vs }
          let r ← tryCatch (do exec P n fn.body; pure none) fun
            | .ret v => pure v
            | .brk | .cont => throw (.stuck "break or continue outside a loop")
            | a => throw a
          modify fun s => { s with locals := saved }
          if let some v := r then chargeVal 2 v
          match fn.ret, r with
          | .void, none => pure none
          | .void, some _ => throw (.stuck s!"{f} is void and returned a value")
          | t, some v =>
              if t.admits v then pure (some v)
              else throw (.stuck s!"{f} returned a value outside its type")
          | _, none => throw (.stuck s!"{f} ended without a return")

def assignAll : List (Option Nat) → List Val → M Unit
  | some x :: xs, v :: vs => do setLocal x v; assignAll xs vs
  | none :: xs, _ :: vs => assignAll xs vs
  | [], _ => pure ()
  | _, [] => throw (.stuck "list() longer than the tuple")

def exec (P : Program) : Nat → Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | n + 1, st => do
    tick 1
    match st with
    | .skip => pure ()
    | .assign x e => do setLocal x (← eval P n e)
    | .setIndex x i e => do
        let k ← asInt (← eval P n i)
        let v ← eval P n e
        let vs ← asVec (← getLocal x)
        if 0 ≤ k ∧ k.toNat < vs.length then setLocal x (.vec (vs.set k.toNat v))
        else throwExc "OutOfBoundsException"
    | .append x e => do
        let v ← eval P n e
        let vs ← asVec (← getLocal x)
        setLocal x (← mkVec (vs ++ [v]))
    | .destructure xs e => do assignAll xs (← asVec (← eval P n e))
    | .expr e => do let _ ← eval P n e
    | .block ss => execList P n ss
    | .ite c t e => do
        if ← asBool (← eval P n c) then exec P n t else exec P n e
    | .loop c post body => do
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
    | .brk => throw .brk
    | .cont => throw .cont
    | .ret none => throw (.ret none)
    | .ret (some e) => do throw (.ret (some (← eval P n e)))
    | .throw cls => throwExc cls

def execList (P : Program) : Nat → List Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure ()
  | n + 1, s :: ss => do
      tick 1
      exec P n s
      execList P n ss

end

/-! ## Running a function

Arguments are checked against the parameter types by `callFunc` (the oracle's
harness passes the same JSON values as Hack literals, and HHVM enforces the
types too). -/

/-- Run `f` on `args` with `fuel` (the recursion bound) and `steps` (the work
budget): its result (`null` for a `void` function, as
HHVM's), or the abrupt end. -/
def run (P : Program) (fuel steps : Nat) (f : String) (args : List Val) : Except Abrupt Val :=
  let go : M (Option Val) := callFunc P fuel f args
  match go.run.run' { locals := [], steps := steps } with
  | .ok none => .ok .null
  | .ok (some v) => .ok v
  | .error a => .error a

end Hack
