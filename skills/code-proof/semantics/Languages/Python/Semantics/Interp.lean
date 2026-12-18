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

public import Python.Semantics.Syntax

/-!
# The interpreter: the definition of the Python slice's semantics

Executable and structurally recursive on fuel, like the C++ interpreter
(`Core/Interp.lean`). The slice is deterministic: no oracle.

Outcomes: a value, or an abrupt end. A raised Python exception is `exn cls`, with
the builtin class name CPython reports (`TypeError`, `IndexError`, ...); its
message is not modelled. `stuck` is outside the slice (never reached by an
accepted program on the inputs the conformance suite exercises; a divergence if
it is); `outOfFuel` bounds the run (a loop that does not end; the drivers
discard such a case only when CPython times out too). Call depth is modelled:
`RecursionError` at `callDepthLimit`.

Each rule cites the CPython 3.12 behaviour it follows: the language reference
(`reference/expressions.html`, "ref") or the C implementation (`Objects/*.c`).
-/

@[expose] public section

namespace Py

inductive Abrupt where
  | brk
  | cont
  | ret (v : Val)
  /-- A Python exception of builtin class `cls` in flight. -/
  | exn (cls : String)
  | stuck (why : String)
  /-- A result beyond the modelled size (`seqLimit`): CPython's outcome there
  depends on the machine's memory (a `MemoryError` or a result), so the drivers
  discard it, like `outOfFuel`. -/
  | resource (why : String)
  | outOfFuel
  deriving Repr, BEq, Inhabited

structure St where
  locals : List (Nat × Val) := []
  heap : Heap := []
  /-- Calls of translated functions in progress (the called function is depth 1). -/
  depth : Nat := 0
  deriving Repr, Inhabited

/-- The deepest call that runs: a call at depth `callDepthLimit + 1` raises
`RecursionError`. CPython's limit counts every frame (`sys.getrecursionlimit()`,
1000 by default, including the caller's own); the oracle sets it so that the
called function's nesting limit is exactly this (`oracle.py`, `CALL_DEPTH`). -/
def callDepthLimit : Nat := 900

abbrev M := ExceptT Abrupt (StateM St)

def throwExn {α} (cls : String) : M α := throw (.exn cls)

/-! ## Locals and the heap -/

/-- A local read before its assignment: `UnboundLocalError` (a subclass of
`NameError`). -/
def getLocal (x : Nat) : M Val := do
  match (← get).locals.lookup x with
  | some v => pure v
  | none => throwExn "UnboundLocalError"

def setLocal (x : Nat) (v : Val) : M Unit :=
  modify fun s => { s with locals := (x, v) :: s.locals.filter (·.1 != x) }

def load (a : Nat) : M (List Val) := do
  match (← get).heap[a]? with
  | some vs => pure vs
  | none => throw (.stuck s!"dangling list reference {a}")

def store (a : Nat) (vs : List Val) : M Unit :=
  modify fun s => { s with heap := s.heap.set a vs }

def alloc (vs : List Val) : M Val := do
  let s ← get
  set { s with heap := s.heap ++ [vs] }
  pure (.list s.heap.length)

/-! ## Truth, numbers, sequences -/

/-- Truth value testing (ref 4.1 "Truth Value Testing"). -/
def truthy : Val → M Bool
  | .none => pure false
  | .bool b => pure b
  | .int z => pure (z != 0)
  | .str s => pure (!s.isEmpty)
  | .tuple vs => pure (!vs.isEmpty)
  | .list a => do pure (!(← load a).isEmpty)

/-- An index or slice bound: an `int` or `bool` (`__index__`). -/
def asIndex? : Val → Option Int := Val.num?

/-- Python's `n * seq` repetition count: non-positive gives the empty sequence. -/
def repeatList {α} (xs : List α) (n : Int) : List α :=
  (List.replicate n.toNat xs).flatten

/-- `PY_SSIZE_T_MAX` on the pinned target (x86_64-linux-gnu, `oracle.toml`). -/
def ssizeMax : Int := 2 ^ 63 - 1

/-- An integer that fits `Py_ssize_t` (`PyNumber_AsSsize_t` with `OverflowError`). -/
def fitsSsize (z : Int) : Bool := -(2 ^ 63) ≤ z && z ≤ ssizeMax

/-- The longest sequence the interpreter builds by repetition. CPython builds
far longer ones when the machine has the memory, and raises `MemoryError` when
it has not; above this the outcome is `resource` (discarded by the drivers). -/
def seqLimit : Nat := 2 ^ 24

/-- `seq * n` (`sequence_repeat` in `Objects/abstract.c`, then `list_repeat`,
`tuplerepeat`, `unicode_repeat`): a count that does not fit `Py_ssize_t` raises
`OverflowError` before the sequence is looked at; an empty sequence or a count
`≤ 0` gives the empty sequence; a result longer than `PY_SSIZE_T_MAX` raises
`OverflowError` for `str` ("repeated string is too long") and `MemoryError`
for `list` and `tuple`. -/
def repeatSeq {α} (xs : List α) (n : Int) (isStr : Bool) : M (List α) := do
  if !fitsSsize n then throwExn "OverflowError"
  if xs.isEmpty || n ≤ 0 then return []
  if (xs.length : Int) > ssizeMax / n then throwExn (if isStr then "OverflowError" else "MemoryError")
  if xs.length * n.toNat > seqLimit then throw (.resource "sequence repetition beyond seqLimit")
  pure (repeatList xs n)

/-- The elements of a sequence value, as values (a `str`'s are its
one-character strings). `none` for a non-sequence. -/
def elems? : Val → M (Option (List Val))
  | .str s => pure (some (s.toList.map fun c => .str (String.singleton c)))
  | .tuple vs => pure (some vs)
  | .list a => do pure (some (← load a))
  | _ => pure none

/-- `seq[i]` (`list_subscript`, `tuplesubscript`, `unicode_getitem`): a negative
index counts from the end; out of range raises `IndexError`; a non-integer index
raises `TypeError`. -/
def index (v i : Val) : M Val := do
  let some z := asIndex? i | throwExn "TypeError"
  let some vs ← elems? v | throwExn "TypeError"
  let n : Int := vs.length
  let k := if z < 0 then z + n else z
  if h : 0 ≤ k ∧ k.toNat < vs.length then pure vs[k.toNat]
  else throwExn "IndexError"

/-- `PySlice_AdjustIndices` for step 1: an omitted bound is the start or the end,
a negative one counts from the end, and both are clamped to `[0, n]`. -/
def adjust (n : Nat) (b : Option Int) (dflt : Nat) : Nat :=
  match b with
  | none => dflt
  | some z =>
      let z := if z < 0 then z + n else z
      if z < 0 then 0 else if z > n then n else z.toNat

/-- The elements of `xs[lo:hi]` for already-evaluated bounds. -/
def sliceList {α} (xs : List α) (lo hi : Option Int) : List α :=
  let l := adjust xs.length lo 0
  let h := adjust xs.length hi xs.length
  (xs.drop l).take (h - l)

/-- A slice bound: `None` (omitted) or an integer; anything else is a
`TypeError` ("slice indices must be integers or None"). -/
def asBound : Option Val → M (Option Int)
  | none | some .none => pure none
  | some v => match asIndex? v with
    | some z => pure (some z)
    | none => throwExn "TypeError"

/-- `seq[lo:hi]`: a new object of the sequence's type. -/
def slice (v : Val) (lo hi : Option Int) : M Val :=
  match v with
  | .str s => pure (.str (String.ofList (sliceList s.toList lo hi)))
  | .tuple vs => pure (.tuple (sliceList vs lo hi))
  | .list a => do alloc (sliceList (← load a) lo hi)
  | _ => throwExn "TypeError"

/-! ## Equality and ordering

Both recurse through list contents, so they take fuel. -/

/-- `a == b` for values of the slice (`PyObject_RichCompare` with `Py_EQ`):
numbers (with `bool`) by value; `None` only to `None`; `str`, `tuple`, `list`
elementwise and same type; different types compare unequal. A list compared
with itself is equal without looking inside (`PyObject_RichCompare`'s identity
shortcut in `list_richcompare`'s element loop). -/
def eqv : Nat → Val → Val → M Bool
  | 0, _, _ => throw .outOfFuel
  | n + 1, a, b =>
    match a.num?, b.num? with
    | some x, some y => pure (x == y)
    | _, _ => match a, b with
      | .none, .none => pure true
      | .str s, .str t => pure (s == t)
      | .tuple xs, .tuple ys => eqvList n xs ys
      | .list p, .list q => do
          if p == q then pure true else eqvList n (← load p) (← load q)
      | _, _ => pure false
where
  eqvList : Nat → List Val → List Val → M Bool
    | 0, _, _ => throw .outOfFuel
    | _ + 1, [], [] => pure true
    | m + 1, x :: xs, y :: ys => do
        -- `PyObject_RichCompareBool`: identical objects are equal.
        let same := match x, y with
          | .list p, .list q => p == q
          | _, _ => false
        if same then eqvList m xs ys
        else if ← eqv m x y then eqvList m xs ys else pure false
    | _ + 1, _, _ => pure false

/-- `a < b` (`Py_LT`): numbers by value, `str` by code points, `tuple` and `list`
lexicographically (first unequal elements decide, else the shorter is less);
anything else raises `TypeError`. -/
def lt : Nat → Val → Val → M Bool
  | 0, _, _ => throw .outOfFuel
  | n + 1, a, b =>
    match a.num?, b.num? with
    | some x, some y => pure (x < y)
    | _, _ => match a, b with
      | .str s, .str t => pure (decide (s.toList.map Char.toNat < t.toList.map Char.toNat))
      | .tuple xs, .tuple ys => ltList n xs ys
      | .list p, .list q => do ltList n (← load p) (← load q)
      | _, _ => throwExn "TypeError"
where
  ltList : Nat → List Val → List Val → M Bool
    | 0, _, _ => throw .outOfFuel
    | _ + 1, [], [] => pure false
    | _ + 1, [], _ :: _ => pure true
    | _ + 1, _ :: _, [] => pure false
    | m + 1, x :: xs, y :: ys => do
        if ← eqv m x y then ltList m xs ys else lt m x y

/-- `a <= b`: as `<` but lexicographic ties are true. Defined as `a < b or a == b`
on numbers and strings, and lexicographically for sequences, which is CPython's
`list_richcompare`/`tuplerichcompare` (first unequal pair decides with the
operator, else lengths compare). -/
def le (n : Nat) (a b : Val) : M Bool := do
  match a.num?, b.num?, a, b with
  | some x, some y, _, _ => pure (x ≤ y)
  | _, _, .str s, .str t =>
      pure (decide (s.toList.map Char.toNat ≤ t.toList.map Char.toNat))
  | _, _, _, _ => do
      -- sequences: not (b < a) is wrong for incomparable elements; use the
      -- lexicographic rule directly.
      let some xs ← elems? a | throwExn "TypeError"
      let some ys ← elems? b | throwExn "TypeError"
      if a.typeName != b.typeName then throwExn "TypeError"
      leList n xs ys
where
  leList : Nat → List Val → List Val → M Bool
    | 0, _, _ => throw .outOfFuel
    | _ + 1, [], _ => pure true
    | _ + 1, _ :: _, [] => pure false
    | m + 1, x :: xs, y :: ys => do
        if ← eqv m x y then leList m xs ys else lt m x y

def isOp (a b : Val) : M Bool :=
  match a, b with
  | .none, .none => pure true
  | .bool x, .bool y => pure (x == y)
  | .list p, .list q => pure (p == q)
  | .none, _ | _, .none | .bool _, _ | _, .bool _ | .list _, _ | _, .list _ => pure false
  -- `is` on two ints, strs or tuples depends on CPython's caching and constant
  -- folding: not modelled.
  | _, _ => throw (.stuck "`is` on int, str or tuple values")

def evalCmp (fuel : Nat) (op : CmpOp) (a b : Val) : M Val := do
  match op with
  | .lt => pure (.bool (← lt fuel a b))
  | .gt => pure (.bool (← lt fuel b a))
  | .le => pure (.bool (← le fuel a b))
  | .ge => pure (.bool (← le fuel b a))
  | .eq => pure (.bool (← eqv fuel a b))
  | .ne => pure (.bool !(← eqv fuel a b))
  | .is => pure (.bool (← isOp a b))
  | .isNot => pure (.bool !(← isOp a b))

/-! ## Arithmetic -/

def evalBin (op : BinOp) (a b : Val) : M Val := do
  match op, a.num?, b.num? with
  | .add, some x, some y => pure (.int (x + y))
  | .sub, some x, some y => pure (.int (x - y))
  | .mul, some x, some y => pure (.int (x * y))
  | .add, _, _ => match a, b with
    | .str s, .str t => pure (.str (s ++ t))
    | .tuple xs, .tuple ys => pure (.tuple (xs ++ ys))
    | .list p, .list q => do alloc ((← load p) ++ (← load q))
    | _, _ => throwExn "TypeError"
  | .mul, _, _ =>
    -- sequence repetition, either operand order (`sq_repeat`)
    match a, b.num?, b, a.num? with
    | .str s, some k, _, _ | _, _, .str s, some k => do
        pure (.str (String.ofList (← repeatSeq s.toList k true)))
    | .tuple xs, some k, _, _ | _, _, .tuple xs, some k => do pure (.tuple (← repeatSeq xs k false))
    | .list p, some k, _, _ | _, _, .list p, some k => do alloc (← repeatSeq (← load p) k false)
    | _, _, _, _ => throwExn "TypeError"
  | .sub, _, _ => throwExn "TypeError"

def evalUn (op : UnOp) (a : Val) : M Val := do
  match op, a.num? with
  | .not, _ => pure (.bool !(← truthy a))
  | .neg, some x => pure (.int (-x))
  | .pos, some x => pure (.int x)
  | _, none => throwExn "TypeError"

/-! ## Builtins -/

/-- `min(...)` (`min_max` in `Python/bltinmodule.c`): the first item `m` such that
no later item is `< m`. -/
def minOf (fuel : Nat) : Val → List Val → M Val
  | m, [] => pure m
  | m, x :: xs => do if ← lt fuel x m then minOf fuel x xs else minOf fuel m xs

/-- Builtin functions, by name. Keyword arguments (`key=`, `default=`) are
rejected by the frontend. -/
def builtin (fuel : Nat) : String → List Val → M Val
  | "len", [v] => do
      match ← elems? v with
      | some vs => pure (.int vs.length)
      | none => throwExn "TypeError"
  | "min", [v] => do
      match ← elems? v with
      | some (x :: xs) => minOf fuel x xs
      | some [] => throwExn "ValueError"
      | none => throwExn "TypeError"
  | "min", x :: y :: ys => minOf fuel x (y :: ys)
  | "min", [] => throwExn "TypeError"
  | "len", _ => throwExn "TypeError"
  | f, _ => throw (.stuck s!"builtin {f} not in the slice")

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
  | n + 1, .cmp op a b => do
      let x ← eval P n a
      let y ← eval P n b
      evalCmp n op x y
  | n + 1, .and a b => do
      let x ← eval P n a
      if ← truthy x then eval P n b else pure x
  | n + 1, .or a b => do
      let x ← eval P n a
      if ← truthy x then pure x else eval P n b
  | n + 1, .ifExp c a b => do
      if ← truthy (← eval P n c) then eval P n a else eval P n b
  | n + 1, .mkList es => do alloc (← evalList P n es)
  | n + 1, .mkTuple es => do pure (.tuple (← evalList P n es))
  | n + 1, .index e i => do
      let v ← eval P n e
      let k ← eval P n i
      index v k
  | n + 1, .slice e lo hi => do
      let v ← eval P n e
      let l ← evalOpt P n lo
      let h ← evalOpt P n hi
      slice v (← asBound l) (← asBound h)
  | n + 1, .call f args => do
      let vs ← evalList P n args
      callFunc P n f vs
  | n + 1, .builtin f args => do
      let vs ← evalList P n args
      builtin n f vs

def evalOpt (P : Program) : Nat → Option Expr → M (Option Val)
  | 0, _ => throw .outOfFuel
  | _ + 1, none => pure none
  | n + 1, some e => do pure (some (← eval P n e))

/-- Left to right (ref 6.16 "Evaluation order"). -/
def evalList (P : Program) : Nat → List Expr → M (List Val)
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure []
  | n + 1, e :: es => do
      let v ← eval P n e
      let vs ← evalList P n es
      pure (v :: vs)

def callFunc (P : Program) : Nat → String → List Val → M Val
  | 0, _, _ => throw .outOfFuel
  | n + 1, f, vs => do
      match P.lookup f with
      | none => throw (.stuck s!"unknown function {f}")
      | some fn =>
          if fn.params.length != vs.length then throwExn "TypeError"
          let saved := (← get).locals
          let d := (← get).depth
          if d ≥ callDepthLimit then throwExn "RecursionError"
          modify fun s => { s with locals := fn.params.zip vs, depth := d + 1 }
          let r ← tryCatch (do exec P n fn.body; pure Val.none) fun
            | .ret v => pure v
            | .brk | .cont => throw (.stuck "break or continue outside a loop")
            | a => throw a
          modify fun s => { s with locals := saved, depth := d }
          pure r

def assignTo (P : Program) : Nat → Target → Val → M Unit
  | 0, _, _ => throw .outOfFuel
  | _ + 1, .var x, v => setLocal x v
  | n + 1, .tuple ts, v => do
      -- Unpacking (`UNPACK_SEQUENCE`): any sequence of exactly the right length;
      -- too few or too many items raise `ValueError`, a non-iterable `TypeError`.
      let some vs ← elems? v | throwExn "TypeError"
      if vs.length != ts.length then throwExn "ValueError"
      assignList P n ts vs

def assignList (P : Program) : Nat → List Target → List Val → M Unit
  | 0, _, _ => throw .outOfFuel
  | n + 1, t :: ts, v :: vs => do
      assignTo P n t v
      assignList P n ts vs
  | _ + 1, _, _ => pure ()

def exec (P : Program) : Nat → Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, .pass => pure ()
  | n + 1, .expr e => do let _ ← eval P n e
  | n + 1, .assign t e => do assignTo P n t (← eval P n e)
  | n + 1, .augAdd x e => do
      let old ← getLocal x
      let v ← eval P n e
      match old with
      -- `list.__iadd__` extends in place with any iterable (`list_inplace_concat`)
      | .list a => do
          let some vs ← elems? v | throwExn "TypeError"
          store a ((← load a) ++ vs)
      | _ => setLocal x (← evalBin .add old v)
  | n + 1, .block ss => execList P n ss
  | n + 1, .ite c t e => do
      if ← truthy (← eval P n c) then exec P n t else exec P n e
  | n + 1, .while c body => do
      if ← truthy (← eval P n c) then
        let r ← tryCatch (do exec P n body; pure true) fun
          | .brk => pure false
          | .cont => pure true
          | a => throw a
        if r then exec P n (.while c body)
  | _ + 1, .brk => throw .brk
  | _ + 1, .cont => throw .cont
  | _ + 1, .ret none => throw (.ret .none)
  | n + 1, .ret (some e) => do throw (.ret (← eval P n e))
  | n + 1, .raise cls args => do
      let _ ← evalList P n args
      throwExn cls

def execList (P : Program) : Nat → List Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure ()
  | n + 1, s :: ss => do
      exec P n s
      execList P n ss

end

/-! ## Running a function on deep values

Arguments and results cross the boundary as `Obj`, trees without references, so
models and the drivers never see heap addresses. -/

inductive Obj where
  | none
  | bool (b : Bool)
  | int (z : Int)
  | str (s : String)
  | tuple (os : List Obj)
  | list (os : List Obj)
  deriving Repr, Inhabited

mutual
/-- Structural equality, by structural recursion (so the kernel evaluates it). -/
def Obj.beq : Obj → Obj → Bool
  | .none, .none => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .tuple as, .tuple bs => Obj.beqList as bs
  | .list as, .list bs => Obj.beqList as bs
  | _, _ => false
def Obj.beqList : List Obj → List Obj → Bool
  | [], [] => true
  | a :: as, b :: bs => Obj.beq a b && Obj.beqList as bs
  | _, _ => false
end

instance : BEq Obj := ⟨Obj.beq⟩

mutual
def Obj.toVal : Obj → M Val
  | .none => pure .none
  | .bool b => pure (.bool b)
  | .int z => pure (.int z)
  | .str s => pure (.str s)
  | .tuple os => do pure (.tuple (← Obj.toVals os))
  | .list os => do alloc (← Obj.toVals os)
def Obj.toVals : List Obj → M (List Val)
  | [] => pure []
  | o :: os => do pure ((← Obj.toVal o) :: (← Obj.toVals os))
end

/-- The tree a value denotes in heap `h`; `none` if fuel runs out (a cyclic
list). -/
def deref (h : Heap) : Nat → Val → Option Obj
  | 0, _ => Option.none
  | _ + 1, .none => some .none
  | _ + 1, .bool b => some (.bool b)
  | _ + 1, .int z => some (.int z)
  | _ + 1, .str s => some (.str s)
  | n + 1, .tuple vs => (vs.mapM (deref h n)).map .tuple
  | n + 1, .list a => do (← h[a]?).mapM (deref h n) |>.map .list

/-- Run `f` on `args` with `fuel`: the result as a tree, or the abrupt end. -/
def run (P : Program) (fuel : Nat) (f : String) (args : List Obj) : Except Abrupt Obj :=
  let (r, s) := ((do callFunc P fuel f (← Obj.toVals args)) : M Val).run.run {}
  match r with
  | .error e => .error e
  | .ok v => match deref s.heap fuel v with
    | some o => .ok o
    | Option.none => .error .outOfFuel

end Py
