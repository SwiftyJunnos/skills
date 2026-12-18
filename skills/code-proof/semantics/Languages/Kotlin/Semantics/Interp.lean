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

public import Kotlin.Semantics.Syntax

/-!
# The interpreter: the definition of the Kotlin slice's semantics

Executable and structurally recursive on fuel, like the Python and Java
interpreters. Kotlin/JVM evaluates a receiver, then the arguments left to right,
each fully, before the call; the slice has no threads, so it is deterministic.

Outcomes: a value, or an abrupt end. A thrown exception is `exn cls`, with the
simple class name the JVM reports (`IllegalArgumentException` from `require`,
`IllegalStateException` from `check`/`error`, `IndexOutOfBoundsException`,
`ArrayIndexOutOfBoundsException`, `NullPointerException` from `!!`, or the class
of a `throw`); its message is not modelled. `stuck` is outside the slice (a value
of a kind the frontend's types exclude): a loud refusal, a divergence in the
drivers if reached. `resource` is a list beyond `maxListLen`, `outOfFuel` the
bound of the run.

The list operations follow the JDK 25.0.4.1 sources (`java/util/ArrayList.java`,
`AbstractList.java`, `Arrays.java`, `Collections.java`) and the Kotlin 2.4.21
stdlib (`kotlin/collections/Collections.kt`, `_Collections.kt`,
`MutableCollections.kt`), including the order of their checks.
-/

@[expose] public section

namespace Kotlin

inductive Abrupt where
  | brk
  | cont
  | ret (v : Val)
  /-- A thrown exception of class `cls` (simple name). -/
  | exn (cls : String)
  | stuck (why : String)
  /-- A list longer than `maxListLen`. -/
  | resource (why : String)
  | outOfFuel
  deriving Repr, BEq, Inhabited

abbrev Locals := List (Nat × Val)

abbrev M := ExceptT Abrupt (StateM Locals)

def throwExn {α} (cls : String) : M α := throw (.exn cls)
def ioobe {α} : M α := throwExn "IndexOutOfBoundsException"

/-- The longest list the slice builds. The JVM's limit is `Integer.MAX_VALUE - 8`
elements (`ArrayList.hugeCapacity`) or the heap; the slice stops far below either,
with `resource`, which the drivers drop only against an oracle value, an
`OutOfMemoryError` or a timeout (`hooks.undecided`). -/
def maxListLen : Nat := 1048576

def getLocal (x : Nat) : M Val := do
  match (← get).lookup x with
  | some v => pure v
  | none => throw (.stuck s!"read of unassigned local {x}")

def setLocal (x : Nat) (v : Val) : M Unit :=
  modify fun s => (x, v) :: s.filter (·.1 != x)

def checkLen (xs : List Int) : M (List Int) :=
  if xs.length > maxListLen then throw (.resource "list beyond maxListLen") else pure xs

def asInt : Val → M Int
  | .int z => pure z
  | _ => throw (.stuck "Int expected")

def asLong : Val → M Int
  | .long z => pure z
  | _ => throw (.stuck "Long expected")

def asBool : Val → M Bool
  | .bool b => pure b
  | _ => throw (.stuck "Boolean expected")

def asList : Val → M (LKind × List Int)
  | .list k xs => pure (k, xs)
  | _ => throw (.stuck "List<Long> expected")

/-- `==` (`equals`) on two `Int`s, two `Long`s, two `Boolean`s, either nullable
(`null` equals only `null`, also when compared with a non-nullable `Int`, `Long`,
`Boolean` or list, which Kotlin allows with a warning), or two lists
(`AbstractList.equals`, `EmptyList.equals`: the same elements in the same order,
whatever the classes). -/
def sameVal : Val → Val → M Bool
  | .int x, .int y | .long x, .long y => pure (x == y)
  | .bool x, .bool y => pure (x == y)
  | .list _ xs, .list _ ys => pure (xs == ys)
  | .null, .null => pure true
  | .null, .int _ | .int _, .null | .null, .long _ | .long _, .null => pure false
  | .null, .bool _ | .bool _, .null | .null, .list _ _ | .list _ _, .null => pure false
  | _, _ => throw (.stuck "== on operands outside the slice")

def evalBin (op : BinOp) (a b : Val) : M Val :=
  match op, a, b with
  | .add, .int x, .int y => pure (.int (wrap32 (x + y)))
  | .add, .long x, .long y => pure (.long (wrap64 (x + y)))
  | .sub, .int x, .int y => pure (.int (wrap32 (x - y)))
  | .sub, .long x, .long y => pure (.long (wrap64 (x - y)))
  | .lt, .int x, .int y | .lt, .long x, .long y => pure (.bool (decide (x < y)))
  | .le, .int x, .int y | .le, .long x, .long y => pure (.bool (decide (x ≤ y)))
  | .gt, .int x, .int y | .gt, .long x, .long y => pure (.bool (decide (x > y)))
  | .ge, .int x, .int y | .ge, .long x, .long y => pure (.bool (decide (x ≥ y)))
  | .eq, a, b => do pure (.bool (← sameVal a b))
  | .ne, a, b => do pure (.bool !(← sameVal a b))
  | _, _, _ => throw (.stuck "operands of mismatched kinds")

/-! ## Lists -/

/-- `xs.get(i)` on a list of class `k`. -/
def listGet (k : LKind) (xs : List Int) (i : Int) : M Int :=
  match k with
  -- `Objects.checkIndex(index, size)` (ArrayList, SubList, RandomAccessSubList);
  -- `SingletonList.get`: `index != 0`; `EmptyList.get`: always.
  | .std | .empty => if 0 ≤ i ∧ i < xs.length then pure (xs.getD i.toNat 0) else ioobe
  -- `Arrays$ArrayList.get`: `a[index]`.
  | .arrays => if 0 ≤ i ∧ i < xs.length then pure (xs.getD i.toNat 0)
      else throwExn "ArrayIndexOutOfBoundsException"

/-- `xs.subList(f, t)` on a list of class `k`; the view is a value (nothing the
slice can reach mutates its backing list). -/
def listSub (k : LKind) (xs : List Int) (f t : Int) : M Val :=
  match k with
  -- `EmptyList.subList`: itself for (0, 0), else `IndexOutOfBoundsException`.
  | .empty => if f == 0 ∧ t == 0 then pure (.list .empty []) else ioobe
  -- `AbstractList.subListRangeCheck(from, to, size)`: `from < 0`, then
  -- `to > size`, then `from > to` (`IllegalArgumentException`).
  | .std | .arrays =>
      if f < 0 then ioobe
      else if t > xs.length then ioobe
      else if f > t then throwExn "IllegalArgumentException"
      else pure (.list .std ((xs.drop f.toNat).take (t.toNat - f.toNat)))

def listCall (m : LMeth) (recv : Val) (args : List Val) : M Val := do
  let (k, xs) ← asList recv
  match m, args with
  | .size, [] => pure (.int xs.length)
  | .isEmpty, [] => pure (.bool xs.isEmpty)
  | .get, [i] => do pure (.long (← listGet k xs (← asInt i)))
  | .subList, [f, t] => do listSub k xs (← asInt f) (← asInt t)
  | .toList, [] => pure (.list (toListKind xs) xs)
  | .toMutableList, [] => pure (.list .std xs)
  | .plus, [c] => do
      let (_, ys) ← asList c
      pure (.list .std (← checkLen (xs ++ ys)))
  | .plusElem, [e] => do pure (.list .std (← checkLen (xs ++ [← asLong e])))
  | _, _ => throw (.stuck "list method with wrong arguments")

/-- A mutating method on the `MutableList` (an `ArrayList`) in local `x`; its
result as `ArrayList` returns it. -/
def mutCall (m : MMeth) (x : Nat) (args : List Val) : M Val := do
  let (_, xs) ← asList (← getLocal x)
  match m, args with
  | .add, [e] => do
      setLocal x (.list .std (← checkLen (xs ++ [← asLong e])))
      pure (.bool true)
  | .addAll, [c] => do
      -- `ArrayList.addAll(c)`: `c.toArray()` first (so `xs.addAll(xs)` doubles).
      let (_, ys) ← asList c
      setLocal x (.list .std (← checkLen (xs ++ ys)))
      pure (.bool !ys.isEmpty)
  | .set, [i, e] => do
      let i ← asInt i
      let e ← asLong e
      -- `Objects.checkIndex(index, size)`
      if 0 ≤ i ∧ i < xs.length then
        setLocal x (.list .std (xs.set i.toNat e))
        pure (.long (xs.getD i.toNat 0))
      else ioobe
  | _, _ => throw (.stuck "MutableList method with wrong arguments")

/-! ## Expressions -/

mutual

def eval (P : Program) : Nat → Expr → M Val
  | 0, _ => throw .outOfFuel
  | _ + 1, .lit v => pure v
  | _ + 1, .var x => getLocal x
  | n + 1, .assign x e => do setLocal x (← eval P n e); pure .unit
  | n + 1, .block es => evalBlock P n es
  | n + 1, .ite c a b => do
      if ← asBool (← eval P n c) then eval P n a else eval P n b
  | n + 1, .while c body => do
      if ← asBool (← eval P n c) then
        let go ← tryCatch (do let _ ← eval P n body; pure true) fun
          | .brk => pure false
          | .cont => pure true
          | a => throw a
        if go then eval P n (.while c body) else pure .unit
      else pure .unit
  | n + 1, .doWhile body c => do
      let go ← tryCatch (do let _ ← eval P n body; pure true) fun
        | .brk => pure false
        | .cont => pure true
        | a => throw a
      -- `continue` in a do-while goes to the condition.
      if go then
        if ← asBool (← eval P n c) then eval P n (.doWhile body c) else pure .unit
      else pure .unit
  | _ + 1, .brk => throw .brk
  | _ + 1, .cont => throw .cont
  | n + 1, .ret e => do throw (.ret (← eval P n e))
  | _ + 1, .throw cls => throwExn cls
  | n + 1, .bin op a b => do
      let x ← eval P n a
      let y ← eval P n b
      evalBin op x y
  | n + 1, .neg a => do
      match ← eval P n a with
      | .int z => pure (.int (wrap32 (-z)))
      | .long z => pure (.long (wrap64 (-z)))
      | _ => throw (.stuck "unaryMinus on a non-number")
  | n + 1, .not a => do pure (.bool !(← asBool (← eval P n a)))
  | n + 1, .and a b => do
      if ← asBool (← eval P n a) then eval P n b else pure (.bool false)
  | n + 1, .or a b => do
      if ← asBool (← eval P n a) then pure (.bool true) else eval P n b
  | n + 1, .i2l a => do pure (.long (← asInt (← eval P n a)))
  | n + 1, .l2i a => do pure (.int (wrap32 (← asLong (← eval P n a))))
  | n + 1, .min a b => do
      let x ← eval P n a
      let y ← eval P n b
      match x, y with
      | .int x, .int y => pure (.int (if x ≤ y then x else y))
      | .long x, .long y => pure (.long (if x ≤ y then x else y))
      | _, _ => throw (.stuck "minOf on mismatched kinds")
  | n + 1, .max a b => do
      let x ← eval P n a
      let y ← eval P n b
      match x, y with
      | .int x, .int y => pure (.int (if x ≥ y then x else y))
      | .long x, .long y => pure (.long (if x ≥ y then x else y))
      | _, _ => throw (.stuck "maxOf on mismatched kinds")
  | n + 1, .notNull a => do
      match ← eval P n a with
      | .null => throwExn "NullPointerException"
      | v => pure v
  | n + 1, .elvis a b => do
      match ← eval P n a with
      | .null => eval P n b
      | v => pure v
  | n + 1, .lcall m r args => do
      let rv ← eval P n r
      let vs ← evalList P n args
      listCall m rv vs
  | n + 1, .mkList k es => do
      let vs ← evalList P n es
      let xs ← vs.mapM asLong
      pure (.list k (← checkLen xs))
  | n + 1, .mcall m x args => do
      let vs ← evalList P n args
      mutCall m x vs
  | n + 1, .pair a b => do
      let x ← eval P n a
      let y ← eval P n b
      pure (.pair x y)
  | n + 1, .fst a => do
      match ← eval P n a with
      | .pair x _ => pure x
      | _ => throw (.stuck "Pair expected")
  | n + 1, .snd a => do
      match ← eval P n a with
      | .pair _ y => pure y
      | _ => throw (.stuck "Pair expected")
  | n + 1, .call f args => do
      let vs ← evalList P n args
      callFunc P n f vs

/-- `{ e1; ...; en }`: each in turn; the value of the last, `Unit` if empty. -/
def evalBlock (P : Program) : Nat → List Expr → M Val
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure .unit
  | n + 1, [e] => eval P n e
  | n + 1, e :: es => do
      let _ ← eval P n e
      evalBlock P n es

/-- Left to right. -/
def evalList (P : Program) : Nat → List Expr → M (List Val)
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure []
  | n + 1, e :: es => do
      let v ← eval P n e
      let vs ← evalList P n es
      pure (v :: vs)

/-- A call of a function of the program: the callee's own locals only; a body
that ends without `return` (a `Unit` function's) returns `Unit`. -/
def callFunc (P : Program) : Nat → String → List Val → M Val
  | 0, _, _ => throw .outOfFuel
  | n + 1, f, vs => do
      match P.lookup f with
      | none => throw (.stuck s!"unknown function {f}")
      | some fn =>
          if fn.params.length != vs.length then throw (.stuck s!"arity of {f}") else
          let saved ← get
          set (fn.params.zip vs |>.map fun ((x, _), v) => (x, v))
          let r ← tryCatch (do let _ ← eval P n fn.body; pure Val.unit) fun
            | .ret v => pure v
            | .brk | .cont => throw (.stuck "break or continue outside a loop")
            | a => throw a
          set saved
          pure r

end

/-! ## Running a function on case arguments -/

/-- A case argument: integers, booleans, `null`, lists of integers. -/
inductive Arg where
  | int (z : Int)
  | bool (b : Bool)
  | null
  | list (zs : List Int)
  deriving Repr, Inhabited

/-- An argument of parameter type `ty`; integers outside the type's range and
`null` for a non-null type are refused (the drivers never pass them). A list
argument is a fresh `java.util.ArrayList`. -/
def argOf : Ty → Arg → Except Abrupt Val
  | .int, .int z | .nint, .int z =>
      if wrap32 z == z then .ok (.int z) else .error (.stuck "Int argument out of range")
  | .long, .int z | .nlong, .int z =>
      if wrap64 z == z then .ok (.long z) else .error (.stuck "Long argument out of range")
  | .nint, .null | .nlong, .null => .ok .null
  | .bool, .bool b => .ok (.bool b)
  | .list, .list zs =>
      if zs.all (fun z => wrap64 z == z) then .ok (.list .std zs)
      else .error (.stuck "list element out of range")
  | _, _ => .error (.stuck "argument does not match the parameter type")

/-- Run `f` on `args` with `fuel`. -/
def run (P : Program) (fuel : Nat) (f : String) (args : List Arg) : Except Abrupt Val :=
  match P.lookup f with
  | none => .error (.stuck s!"unknown function {f}")
  | some fn =>
      if fn.params.length != args.length then .error (.stuck s!"arity of {f}") else
      match (fn.params.zip args).mapM (fun ((_, ty), a) => argOf ty a) with
      | .error e => .error e
      | .ok vs => ((callFunc P fuel f vs).run.run' [])

end Kotlin
