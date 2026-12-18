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

public import JavaScript.Semantics.Syntax

/-!
# The interpreter: the definition of the JavaScript slice's semantics

Executable and structurally recursive on fuel, like the Python interpreter
(`Languages/Python/Semantics/Interp.lean`). The slice is deterministic.

Outcomes: a value, or an abrupt end. A thrown error is `exn cls`, with the
constructor name Node reports (`TypeError`, `RangeError`, `ReferenceError`,
`Error`); its message is not modelled. `stuck` is outside the slice (a coercion
the slice does not model, such as `null + 1` or `[1] < 2`): the frontend rejects
every program that could reach one with arguments inside its signatures
(`Func.sig`, checked by `run`), so it is a second line of defence, a divergence in
the drivers if reached. `range` is a Number result beyond the safe
integers (JavaScript gives a rounded double; the slice does not model doubles; the
instrumented oracle reports the same point as `RANGE`), `resource` an argument
list beyond `spreadLimit`, `outOfFuel` the bound of the run; the drivers drop a
case only on the last two, and only against the oracle outcomes `hooks.undecided`
names.

Each rule cites ECMA-262 (2025, "spec") or the observed behaviour of the pinned
Node where V8 decides.
-/

@[expose] public section

namespace Js

inductive Abrupt where
  | brk
  | cont
  | ret (v : Val)
  /-- A thrown error of builtin class `cls`. -/
  | exn (cls : String)
  | stuck (why : String)
  /-- A Number result outside the safe integers. -/
  | range (why : String)
  /-- An argument list beyond `spreadLimit`. -/
  | resource (why : String)
  | outOfFuel
  deriving Repr, BEq, Inhabited

structure St where
  /-- Initialised bindings; a slot absent here is uninitialised (TDZ). -/
  locals : List (Nat × Val) := []
  heap : Heap := []
  deriving Repr, Inhabited

abbrev M := ExceptT Abrupt (StateM St)

def throwExn {α} (cls : String) : M α := throw (.exn cls)

/-! ## Bindings and the heap -/

/-- A read of an uninitialised binding: `ReferenceError` (spec 9.1.1.1.6
GetBindingValue). -/
def getLocal (x : Nat) : M Val := do
  match (← get).locals.lookup x with
  | some v => pure v
  | none => throwExn "ReferenceError"

def initLocal (x : Nat) (v : Val) : M Unit :=
  modify fun s => { s with locals := (x, v) :: s.locals.filter (·.1 != x) }

/-- Assignment to a `let` binding or parameter: `ReferenceError` while it is
uninitialised (spec 9.1.1.1.5 SetMutableBinding). -/
def setLocal (x : Nat) (v : Val) : M Unit := do
  let _ ← getLocal x
  initLocal x v

def clearLocals (xs : List Nat) : M Unit :=
  modify fun s => { s with locals := s.locals.filter (fun p => !xs.contains p.1) }

def load (a : Nat) : M (List Val) := do
  match (← get).heap[a]? with
  | some vs => pure vs
  | none => throw (.stuck s!"dangling array reference {a}")

def store (a : Nat) (vs : List Val) : M Unit :=
  modify fun s => { s with heap := s.heap.set a vs }

def alloc (vs : List Val) : M Val := do
  let s ← get
  set { s with heap := s.heap ++ [vs] }
  pure (.arr s.heap.length)

/-! ## Numbers, truth, equality -/

/-- A Number result: in the slice only if it is a safe integer. -/
def mkNum (z : Int) : M Val :=
  if isSafe z then pure (.num z) else throw (.range "Number result beyond 2^53 - 1")

/-- ToBoolean (spec 7.1.2). -/
def truthy : Val → Bool
  | .undef | .null => false
  | .bool b => b
  | .num z => z != 0
  | .arr _ => true

/-- IsStrictlyEqual (spec 7.2.15): same type and value; arrays by identity. -/
def strictEq : Val → Val → Bool
  | .undef, .undef | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .arr p, .arr q => p == q
  | _, _ => false

def num? : Val → Option Int
  | .num z => some z
  | _ => none

/-- `+`, `-`, `<`, `<=`, `>`, `>=`, `===`, `!==`. The arithmetic and relational
operators on two Numbers only: any other operand needs ToPrimitive/ToNumber
coercions (spec 13.15.3 ApplyStringOrNumericBinaryOperator, 7.2.13
IsLessThan) the slice does not model. -/
def evalBin (op : BinOp) (a b : Val) : M Val :=
  match op with
  | .seq => pure (.bool (strictEq a b))
  | .sne => pure (.bool !(strictEq a b))
  | _ => match num? a, num? b with
    | some x, some y => match op with
      | .add => mkNum (x + y)
      | .sub => mkNum (x - y)
      | .lt => pure (.bool (decide (x < y)))
      | .le => pure (.bool (decide (x ≤ y)))
      | .gt => pure (.bool (decide (x > y)))
      | .ge => pure (.bool (decide (x ≥ y)))
      | .seq | .sne => pure (.bool false)  -- handled above
    | _, _ => throw (.stuck "arithmetic or comparison on a non-Number (coercion)")

def evalUn (op : UnOp) (a : Val) : M Val :=
  match op, a with
  | .not, v => pure (.bool !(truthy v))
  | .neg, .num z => mkNum (-z)
  | .neg, _ => throw (.stuck "unary - on a non-Number (coercion)")

/-! ## Arrays -/

/-- `e[i]` (spec 13.3.2): on an array, the element at a Number index in range,
else `undefined` (no bounds error; a negative index is a missing property).
Any other receiver or key needs ToPropertyKey of the key and a lookup on a
prototype or a `TypeError` whose order against the key's conversion the slice
does not model: stuck (the frontend admits only an array receiver and a Number
key, statically). -/
def index (v i : Val) : M Val := do
  match v with
  | .undef | .null | .bool _ | .num _ => throw (.stuck "indexing a non-array (ToPropertyKey)")
  | .arr a =>
    match i with
    | .num z =>
      let vs ← load a
      if h : 0 ≤ z ∧ z.toNat < vs.length then pure vs[z.toNat] else pure .undef
    | _ => throw (.stuck "array index that is not a Number (ToPropertyKey)")

/-- `e.length`: an array's length; `TypeError` on `undefined`/`null`; `undefined`
on a boolean or Number. -/
def length (v : Val) : M Val := do
  match v with
  | .undef | .null => throwExn "TypeError"
  | .bool _ | .num _ => pure .undef
  | .arr a => pure (.num (← load a).length)

/-- The receiver of a method call `v.m(args)` for `m` one of `slice`,
`concat`, `push` (spec 13.3.6.1, then 13.3.2.1): reading the property of
`undefined`/`null` is a `TypeError` before the arguments are evaluated; on a
boolean or Number the property is `undefined`, so the call throws `TypeError`
("not a function") after the arguments are evaluated (`none` here). -/
def recv : Val → M (Option Nat)
  | .undef | .null => throwExn "TypeError"
  | .bool _ | .num _ => pure none
  | .arr a => pure (some a)

def asArr : Option Nat → M Nat
  | some a => pure a
  | none => throwExn "TypeError"

/-- A relative index of `Array.prototype.slice` (spec 23.1.3.28 steps 3-8),
already ToIntegerOrInfinity: negative counts from the end, then clamped to
`[0, n]`. -/
def relIndex (n : Nat) (z : Int) : Nat :=
  if z < 0 then (if z + n < 0 then 0 else (z + n).toNat) else if z > n then n else z.toNat

/-- A `slice` bound: `undefined` takes the default, a Number is used; any other
value needs ToNumber: stuck. -/
def sliceBound (n : Nat) (dflt : Nat) : Val → M Nat
  | .undef => pure dflt
  | .num z => pure (relIndex n z)
  | _ => throw (.stuck "slice bound that is not a Number or undefined (ToNumber)")

/-- The elements of `xs.slice(lo, hi)` for already-evaluated bounds. -/
def sliceList {α} (xs : List α) (lo hi : Nat) : List α :=
  (xs.drop lo).take (hi - lo)

/-- `a.slice(start, end)` (spec 23.1.3.28): a new array (a shallow copy).
Missing arguments are `undefined`; extra ones are ignored. -/
def slice (a : Nat) (args : List Val) : M Val := do
  let vs ← load a
  let n := vs.length
  let lo ← sliceBound n 0 (args.getD 0 .undef)
  let hi ← sliceBound n n (args.getD 1 .undef)
  alloc (sliceList vs lo hi)

/-- `a.concat(args)` (spec 23.1.3.2): a new array of `a`'s elements, then for
each argument its elements if it is an array (`IsConcatSpreadable`, no
`Symbol.isConcatSpreadable` in the slice), else the argument itself. -/
def concat (a : Nat) (args : List Val) : M Val := do
  let mut out ← load a
  for v in args do
    match v with
    | .arr b => out := out ++ (← load b)
    | v => out := out ++ [v]
  alloc out

/-- The longest argument list a spread call builds in the slice. V8 builds a
call's arguments on the machine stack: a spread of about 125 000 elements throws
`RangeError` (Maximum call stack size exceeded) at top level, fewer when deeper
(measured: 120 000 succeed at depth 50 and fail at depth 500). 65 536 succeed at
every depth the slice reaches (the frontend bounds the stack weight of a call
path, `js2lhl.check_stack`; measured to 3x that bound); beyond, the outcome is
`resource`. -/
def spreadLimit : Nat := 65536

/-- The elements a spread argument `...v` contributes (spec 13.3.8.1,
ArgumentListEvaluation, through the array iterator): an array's elements; for
`undefined`, `null`, booleans and Numbers (not iterable) a `TypeError`. -/
def spreadOf : Val → M (List Val)
  | .arr b => load b
  | _ => throwExn "TypeError"

/-- `Math.min(args)` (spec 21.3.2.25) on Numbers: the least. Any other argument
needs ToNumber: stuck. The frontend admits only non-empty argument lists. -/
def minOf : List Val → M Val
  | [] => throw (.stuck "Math.min() without arguments (Infinity)")
  | v :: vs => do
    let some z := num? v | throw (.stuck "Math.min of a non-Number (ToNumber)")
    let mut m := z
    for w in vs do
      let some y := num? w | throw (.stuck "Math.min of a non-Number (ToNumber)")
      if y < m then m := y
    pure (.num m)

/-! ## Expressions and statements -/

mutual

def eval (P : Program) : Nat → Expr → M Val
  | 0, _ => throw .outOfFuel
  | _ + 1, .const v => pure v
  | _ + 1, .var x => getLocal x
  | n + 1, .bin op a b => do
      let x ← eval P n a
      let y ← eval P n b
      evalBin op x y
  | n + 1, .un op a => do evalUn op (← eval P n a)
  | n + 1, .and a b => do
      let x ← eval P n a
      if truthy x then eval P n b else pure x
  | n + 1, .or a b => do
      let x ← eval P n a
      if truthy x then pure x else eval P n b
  | n + 1, .cond c a b => do
      if truthy (← eval P n c) then eval P n a else eval P n b
  | n + 1, .mkArr es => do alloc (← evalList P n es)
  | n + 1, .index e i => do
      let v ← eval P n e
      let k ← eval P n i
      index v k
  | n + 1, .length e => do length (← eval P n e)
  | n + 1, .slice e args => do
      let r ← recv (← eval P n e)
      let vs ← evalList P n args
      slice (← asArr r) vs
  | n + 1, .concat e args => do
      let r ← recv (← eval P n e)
      let vs ← evalList P n args
      concat (← asArr r) vs
  | n + 1, .push e args => do
      let r ← recv (← eval P n e)
      let vs ← evalArgs P n args
      let a ← asArr r
      let old ← load a
      store a (old ++ vs)
      mkNum (old.length + vs.length)
  | n + 1, .min args => do minOf (← evalList P n args)
  | n + 1, .call f args => do
      let vs ← evalList P n args
      callFunc P n f vs

/-- Left to right (spec 13.3.8.1). -/
def evalList (P : Program) : Nat → List Expr → M (List Val)
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure []
  | n + 1, e :: es => do
      let v ← eval P n e
      let vs ← evalList P n es
      pure (v :: vs)

/-- An argument list with spread elements, left to right; a list longer than
`spreadLimit` is `resource`. -/
def evalArgs (P : Program) : Nat → List (Bool × Expr) → M (List Val)
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure []
  | n + 1, (sp, e) :: es => do
      let v ← eval P n e
      let here ← if sp then spreadOf v else pure [v]
      let rest ← evalArgs P n es
      let all := here ++ rest
      if all.length > spreadLimit then throw (.resource "argument list beyond spreadLimit")
      pure all

/-- A call (spec 10.2.1 [[Call]], 10.2.11 FunctionDeclarationInstantiation):
missing arguments are `undefined`, extra ones are dropped; the callee's own
bindings only (no closures); the result is `undefined` without a `return`. -/
def callFunc (P : Program) : Nat → String → List Val → M Val
  | 0, _, _ => throw .outOfFuel
  | n + 1, f, vs => do
      match P.lookup f with
      | none => throw (.stuck s!"unknown function {f}")
      | some fn =>
          let saved := (← get).locals
          let args := fn.params.mapIdx fun i x => (x, vs.getD i .undef)
          -- A later parameter of the same slot cannot occur: the frontend
          -- rejects duplicate parameters (a strict-mode early error).
          modify fun s => { s with locals := args }
          let r ← tryCatch (do exec P n fn.body; pure Val.undef) fun
            | .ret v => pure v
            | .brk | .cont => throw (.stuck "break or continue outside a loop")
            | a => throw a
          modify fun s => { s with locals := saved }
          pure r

def exec (P : Program) : Nat → Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, .skip => pure ()
  | n + 1, .expr e => do let _ ← eval P n e
  | n + 1, .decl x e => do initLocal x (← eval P n e)
  | n + 1, .assign x e => do setLocal x (← eval P n e)
  | n + 1, .destr d xs e => do
      let v ← eval P n e
      -- Array destructuring (spec 8.6.2 IteratorBindingInitialization): the
      -- value must be iterable; missing elements are `undefined`.
      let vs ← spreadOf v
      let set1 := if d then initLocal else setLocal
      for (x, i) in xs.zipIdx do
        set1 x (vs.getD i .undef)
  | n + 1, .block clear ss => do
      clearLocals clear
      execList P n ss
  | n + 1, .ite c t e => do
      if truthy (← eval P n c) then exec P n t else exec P n e
  | n + 1, .while c body step => do
      if truthy (← eval P n c) then
        let r ← tryCatch (do exec P n body; pure true) fun
          | .brk => pure false
          | .cont => pure true
          | a => throw a
        if r then
          exec P n step
          exec P n (.while c body step)
  | _ + 1, .brk => throw .brk
  | _ + 1, .cont => throw .cont
  | _ + 1, .ret none => throw (.ret .undef)
  | n + 1, .ret (some e) => do throw (.ret (← eval P n e))
  | _ + 1, .throw cls => throwExn cls

def execList (P : Program) : Nat → List Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure ()
  | n + 1, s :: ss => do
      exec P n s
      execList P n ss

end

/-! ## Running a function on deep values

Arguments and results cross the boundary as `Obj`, trees without references. -/

inductive Obj where
  | undef
  | null
  | bool (b : Bool)
  | num (z : Int)
  | arr (os : List Obj)
  deriving Repr, Inhabited

mutual
/-- Structural equality, by structural recursion (so the kernel evaluates it). -/
def Obj.beq : Obj → Obj → Bool
  | .undef, .undef | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .arr as, .arr bs => Obj.beqList as bs
  | _, _ => false
def Obj.beqList : List Obj → List Obj → Bool
  | [], [] => true
  | a :: as, b :: bs => Obj.beq a b && Obj.beqList as bs
  | _, _ => false
end

instance : BEq Obj := ⟨Obj.beq⟩

mutual
def Obj.toVal : Obj → M Val
  | .undef => pure .undef
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .num z => pure (.num z)
  | .arr os => do alloc (← Obj.toVals os)
def Obj.toVals : List Obj → M (List Val)
  | [] => pure []
  | o :: os => do pure ((← Obj.toVal o) :: (← Obj.toVals os))
end

/-- The tree a value denotes in heap `h`; `none` if fuel runs out (a cyclic
array). -/
def deref (h : Heap) : Nat → Val → Option Obj
  | 0, _ => none
  | _ + 1, .undef => some .undef
  | _ + 1, .null => some .null
  | _ + 1, .bool b => some (.bool b)
  | _ + 1, .num z => some (.num z)
  | n + 1, .arr a => do (← h[a]?).mapM (deref h n) |>.map .arr

def Obj.kind : Obj → Kind
  | .undef => .undef
  | .null => .null
  | .bool _ => .bool
  | .num _ => .num
  | .arr _ => .arr

def Kind.beq : Kind → Kind → Bool
  | .undef, .undef | .null, .null | .bool, .bool | .num, .num | .arr, .arr => true
  | _, _ => false

/-- The arguments of a call from outside fit the callee's signature: one kind
list per parameter, and each argument (a missing one is `undefined`) of a kind
in its list. -/
def sigOk (fn : Func) (args : List Obj) : Bool :=
  fn.sig.length == fn.params.length &&
    (fn.sig.zipIdx.all fun (ks, i) => ks.any (Kind.beq ((args.getD i .undef).kind)))

/-- Run `f` on `args` with `fuel`: the result as a tree, or the abrupt end. A
call outside the signature the frontend inferred is `stuck` (the frontend's
guarantee that no coercion is reached holds only inside it). -/
def run (P : Program) (fuel : Nat) (f : String) (args : List Obj) : Except Abrupt Obj :=
  match P.lookup f with
  | some fn => if sigOk fn args then runUnchecked P fuel f args
      else .error (.stuck s!"arguments of {f} outside its signature")
  | none => .error (.stuck s!"unknown function {f}")
where
  runUnchecked (P : Program) (fuel : Nat) (f : String) (args : List Obj) : Except Abrupt Obj :=
  let (r, s) := ((do callFunc P fuel f (← Obj.toVals args)) : M Val).run.run {}
  match r with
  | .error e => .error e
  | .ok v => match deref s.heap fuel v with
    | some o => .ok o
    | none => .error .outOfFuel

end Js
