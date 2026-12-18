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

public import Java.Semantics.Syntax

/-!
# The interpreter: the definition of the Java slice's semantics

Executable and structurally recursive on fuel, like the Python interpreter
(`Languages/Python/Semantics/Interp.lean`). The slice is deterministic: Java
evaluates operands and arguments left to right, each fully before the operation
(JLS 15.7), and the slice has no threads.

Outcomes: a value, or an abrupt end. A thrown exception is `exn cls`, with the
simple class name the JVM reports (`NullPointerException`,
`IndexOutOfBoundsException`, `IllegalArgumentException`,
`ConcurrentModificationException`, or the class of a `throw`); its message is not
modelled. `stuck` is outside the slice (a value of a kind the frontend's
conversions exclude): a loud refusal, a divergence in the drivers if reached.
`resource` is a list beyond `maxListLen`, `outOfFuel` the bound of the run.

The list operations follow `java.util.ArrayList` and `ArrayList.SubList` of the
pinned JDK source (`src/java.base/share/classes/java/util/ArrayList.java` at
`jdk-25.0.4.1-ga`; "AL" below), including the order of their checks.
-/

@[expose] public section

namespace Java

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

structure St where
  locals : List (Nat × Val) := []
  heap : Heap := []
  deriving Repr, Inhabited

abbrev M := ExceptT Abrupt (StateM St)

def throwExn {α} (cls : String) : M α := throw (.exn cls)
def npe {α} : M α := throwExn "NullPointerException"
def ioobe {α} : M α := throwExn "IndexOutOfBoundsException"
def cme {α} : M α := throwExn "ConcurrentModificationException"

/-- The longest list the slice builds. The JVM's limit is `Integer.MAX_VALUE - 8`
elements (AL `hugeCapacity`) or the heap; the slice stops far below either, with
`resource`, which the drivers drop only against an oracle value, an
`OutOfMemoryError` or a timeout (`hooks.undecided`). -/
def maxListLen : Nat := 1048576

/-! ## Locals and the heap -/

def getLocal (x : Nat) : M Val := do
  match (← get).locals.lookup x with
  | some v => pure v
  | none => throw (.stuck s!"read of unassigned local {x}")

def setLocal (x : Nat) (v : Val) : M Unit :=
  modify fun s => { s with locals := (x, v) :: s.locals.filter (·.1 != x) }

def load (a : Nat) : M Obj := do
  match (← get).heap[a]? with
  | some o => pure o
  | none => throw (.stuck s!"dangling reference {a}")

def store (a : Nat) (o : Obj) : M Unit :=
  modify fun s => { s with heap := s.heap.set a o }

def alloc (o : Obj) : M Val := do
  let s ← get
  set { s with heap := s.heap ++ [o] }
  pure (.ref s.heap.length)

def checkLen (n : Nat) : M Unit :=
  if n > maxListLen then throw (.resource "list beyond maxListLen") else pure ()

/-! ## Numbers -/

def asInt : Val → M Int
  | .int z => pure z
  | _ => throw (.stuck "int expected")

def asLong : Val → M Int
  | .long z => pure z
  | _ => throw (.stuck "long expected")

def asBool : Val → M Bool
  | .bool b => pure b
  | _ => throw (.stuck "boolean expected")

/-- `==` on two operands of one kind (JLS 15.21): numbers and booleans by value,
references (and `null`) by identity. A `.long` against `.null` is a `Long` box
compared with `null` (`x == null`): false. -/
def sameVal : Val → Val → M Bool
  | .int x, .int y | .long x, .long y => pure (x == y)
  | .bool x, .bool y => pure (x == y)
  | .ref a, .ref b => pure (a == b)
  | .null, .null => pure true
  | .null, .ref _ | .ref _, .null | .null, .long _ | .long _, .null => pure false
  | _, _ => throw (.stuck "== on operands of mismatched kinds")

/-- `+`, `-`, comparisons and `==`/`!=` (JLS 15.18.2, 15.20.1, 15.21). The frontend
has already applied binary numeric promotion (JLS 5.6), so numeric operands are
two `int`s or two `long`s. `==` on references is identity; the frontend rejects
`==` between two boxes (`Long`), so `.long` operands are always primitive. -/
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

/-! ## Lists: `java.util.ArrayList` and `ArrayList.SubList` -/

/-- `Objects.checkIndex(i, n)`: `IndexOutOfBoundsException` unless `0 ≤ i < n`. -/
def checkIndex (i : Int) (n : Nat) : M Nat :=
  if 0 ≤ i ∧ i < n then pure i.toNat else ioobe

/-- `AbstractList.subListRangeCheck(from, to, size)` (AL `subList`). -/
def subListRangeCheck (f t : Int) (n : Nat) : M (Nat × Nat) :=
  if f < 0 then ioobe
  else if t > n then ioobe
  else if f > t then throwExn "IllegalArgumentException"
  else pure (f.toNat, t.toNat)

/-- The `ArrayList` at `a`. -/
def loadAList (a : Nat) : M (List Val × Nat) := do
  match ← load a with
  | .alist es m => pure (es, m)
  | _ => throw (.stuck "ArrayList expected")

/-- `SubList.checkForComodification`: the root's `modCount` is the one the view
expects. -/
def checkComod (root mod : Nat) : M Unit := do
  let (_, m) ← loadAList root
  if m == mod then pure () else cme

/-- The list object a reference denotes: `NullPointerException` on `null` (the
receiver of a method call is checked after the arguments are evaluated, JLS
15.12.4.4). -/
def asRef : Val → M Nat
  | .ref a => pure a
  | .null => npe
  | _ => throw (.stuck "reference expected")

/-- `c.size()` of a list argument (`SubList.size` checks for comodification). -/
def sizeOf (c : Val) : M Nat := do
  match ← load (← asRef c) with
  | .alist es _ => pure es.length
  | .sub r _ _ n m => do checkComod r m; pure n
  | _ => throw (.stuck "list expected")

/-- `c.toArray()` of a list argument: a snapshot of its elements
(`SubList.toArray` checks for comodification first). -/
def toArray (c : Val) : M (List Val) := do
  match ← load (← asRef c) with
  | .alist es _ => pure es
  | .sub r _ off n m => do
      checkComod r m
      let (es, _) ← loadAList r
      pure ((es.drop off).take n)
  | _ => throw (.stuck "list expected")

/-- Insert `xs` into the `ArrayList` at `a` at index `i`, incrementing its
`modCount` (AL `add(int, E)`, `addAll(int, Collection)`). -/
def rootInsert (a i : Nat) (xs : List Val) : M Unit := do
  let (es, m) ← loadAList a
  checkLen (es.length + xs.length)
  store a (.alist (es.take i ++ xs ++ es.drop i) (bumpMod m))

/-- `SubList.updateSizeAndModCount(d)`: this view and each parent grow by `d` and
take the root's `modCount`. The chain is finite (each parent was allocated
earlier); `fuel` bounds the walk. -/
def updateSizeAndModCount (d : Nat) : Nat → Option Nat → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, none => pure ()
  | n + 1, some v => do
      match ← load v with
      | .sub r p off sz _ =>
          let (_, m) ← loadAList r
          store v (.sub r p off (sz + d) m)
          updateSizeAndModCount d n p
      | _ => throw (.stuck "SubList expected")

def asIndex (v : Val) : M Int := asInt v

/-- `recv.m(args)` for a list method of the slice, on evaluated operands. -/
def listCall (m : LMeth) (recv : Val) (args : List Val) : M Val := do
  let a ← asRef recv
  match ← load a, m, args with
  -- ArrayList (AL `size`, `isEmpty`, `get`, `set`, `add(E)`, `addAll`, `subList`)
  | .alist es _, .size, [] => pure (.int es.length)
  | .alist es _, .isEmpty, [] => pure (.bool es.isEmpty)
  | .alist es _, .get, [i] => do
      let k ← checkIndex (← asIndex i) es.length
      pure (es.getD k .null)
  | .alist es md, .set, [i, v] => do
      let k ← checkIndex (← asIndex i) es.length
      store a (.alist (es.set k v) md)
      pure (es.getD k .null)
  | .alist es _, .add, [v] => do
      rootInsert a es.length [v]
      pure (.bool true)
  | .alist _ _, .addAll, [c] => do
      let xs ← toArray c
      -- `modCount++` happens even when `c` is empty (AL `addAll(Collection)`).
      let (es, md) ← loadAList a
      checkLen (es.length + xs.length)
      store a (.alist (es ++ xs) (bumpMod md))
      pure (.bool !xs.isEmpty)
  | .alist es md, .subList, [f, t] => do
      let (lo, hi) ← subListRangeCheck (← asIndex f) (← asIndex t) es.length
      alloc (.sub a none lo (hi - lo) md)
  -- SubList (AL `SubList`; `isEmpty` and `add(E)` are `AbstractCollection`'s and
  -- `AbstractList`'s, through `size()`)
  | .sub r _ _ sz md, .size, [] => do checkComod r md; pure (.int sz)
  | .sub r _ _ sz md, .isEmpty, [] => do checkComod r md; pure (.bool (sz == 0))
  | .sub r _ off sz md, .get, [i] => do
      let k ← checkIndex (← asIndex i) sz
      checkComod r md
      let (es, _) ← loadAList r
      pure (es.getD (off + k) .null)
  | .sub r _ off sz md, .set, [i, v] => do
      let k ← checkIndex (← asIndex i) sz
      checkComod r md
      let (es, rm) ← loadAList r
      store r (.alist (es.set (off + k) v) rm)
      pure (es.getD (off + k) .null)
  | .sub r _ off sz md, .add, [v] => do
      checkComod r md                 -- size()
      checkComod r md                 -- add(int, E)
      rootInsert r (off + sz) [v]
      updateSizeAndModCount 1 ((← get).heap.length + 1) (some a)
      pure (.bool true)
  | .sub r _ off sz md, .addAll, [c] => do
      -- `addAll(this.size, c)`: no check before `c.size()`.
      let n ← sizeOf c
      if n == 0 then pure (.bool false) else
      checkComod r md
      let xs ← toArray c
      rootInsert r (off + sz) xs
      updateSizeAndModCount xs.length ((← get).heap.length + 1) (some a)
      pure (.bool true)
  | .sub r _ off sz md, .subList, [f, t] => do
      let (lo, hi) ← subListRangeCheck (← asIndex f) (← asIndex t) sz
      alloc (.sub r (some a) (off + lo) (hi - lo) md)
  | _, _, _ => throw (.stuck "list method on a non-list or with wrong arguments")

/-! ## Conversions and records -/

/-- Unboxing (JLS 5.1.8): `NullPointerException` on `null`. -/
def unbox : Val → M Val
  | .long z => pure (.long z)
  | .null => npe
  | _ => throw (.stuck "unboxing of a non-Long")

/-- The accessor of component `i` of the record a reference denotes
(`NullPointerException` on `null`). -/
def field (v : Val) (i : Nat) : M Val := do
  match ← load (← asRef v) with
  | .record _ fs => match fs[i]? with
    | some x => pure x
    | none => throw (.stuck "record component out of range")
  | _ => throw (.stuck "record expected")

/-! ## Expressions and statements -/

mutual

def eval (P : Program) : Nat → Expr → M Val
  | 0, _ => throw .outOfFuel
  | _ + 1, .lit v => pure v
  | _ + 1, .var x => getLocal x
  | n + 1, .bin op a b => do
      let x ← eval P n a
      let y ← eval P n b
      evalBin op x y
  | n + 1, .neg a => do
      match ← eval P n a with
      | .int z => pure (.int (wrap32 (-z)))
      | .long z => pure (.long (wrap64 (-z)))
      | _ => throw (.stuck "unary - on a non-number")
  | n + 1, .not a => do pure (.bool !(← asBool (← eval P n a)))
  | n + 1, .and a b => do
      if ← asBool (← eval P n a) then eval P n b else pure (.bool false)
  | n + 1, .or a b => do
      if ← asBool (← eval P n a) then pure (.bool true) else eval P n b
  | n + 1, .cond c a b => do
      if ← asBool (← eval P n c) then eval P n a else eval P n b
  | n + 1, .i2l a => do pure (.long (← asInt (← eval P n a)))
  | n + 1, .l2i a => do pure (.int (wrap32 (← asLong (← eval P n a))))
  | n + 1, .box a => do pure (.long (← asLong (← eval P n a)))
  | n + 1, .unbox a => do unbox (← eval P n a)
  | n + 1, .min a b => do
      let x ← eval P n a
      let y ← eval P n b
      match x, y with
      | .int x, .int y => pure (.int (if x ≤ y then x else y))
      | .long x, .long y => pure (.long (if x ≤ y then x else y))
      | _, _ => throw (.stuck "Math.min on mismatched kinds")
  | _ + 1, .newList none => alloc (.alist [] 0)
  | n + 1, .newList (some c) => do
      -- `ArrayList(Collection c)`: `c.toArray()` (NPE on `null`).
      let xs ← toArray (← eval P n c)
      alloc (.alist xs 0)
  | n + 1, .lcall m r args => do
      let rv ← eval P n r
      let vs ← evalList P n args
      listCall m rv vs
  | n + 1, .newRecord c args => do
      let vs ← evalList P n args
      alloc (.record c vs)
  | n + 1, .field e i => do field (← eval P n e) i
  | n + 1, .call f args => do
      let vs ← evalList P n args
      callFunc P n f vs

/-- Left to right (JLS 15.12.4.2). -/
def evalList (P : Program) : Nat → List Expr → M (List Val)
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure []
  | n + 1, e :: es => do
      let v ← eval P n e
      let vs ← evalList P n es
      pure (v :: vs)

/-- A static method call (JLS 15.12.4): the callee's own locals only; the result
of a method without `return` (a `void` method) is `null`, never used as a value
(the frontend admits `void` calls only as statements). -/
def callFunc (P : Program) : Nat → String → List Val → M Val
  | 0, _, _ => throw .outOfFuel
  | n + 1, f, vs => do
      match P.lookup f with
      | none => throw (.stuck s!"unknown method {f}")
      | some fn =>
          if fn.params.length != vs.length then throw (.stuck s!"arity of {f}") else
          let saved := (← get).locals
          modify fun s => { s with locals := fn.params.zip vs |>.map fun ((x, _), v) => (x, v) }
          let r ← tryCatch (do exec P n fn.body; pure Val.null) fun
            | .ret v => pure v
            | .brk | .cont => throw (.stuck "break or continue outside a loop")
            | a => throw a
          modify fun s => { s with locals := saved }
          pure r

def exec (P : Program) : Nat → Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, .skip => pure ()
  | n + 1, .expr e => do let _ ← eval P n e
  | n + 1, .assign x e => do setLocal x (← eval P n e)
  | n + 1, .block ss => execList P n ss
  | n + 1, .ite c t e => do
      if ← asBool (← eval P n c) then exec P n t else exec P n e
  | n + 1, .while c body step => do
      if ← asBool (← eval P n c) then
        let r ← tryCatch (do exec P n body; pure true) fun
          | .brk => pure false
          | .cont => pure true
          | a => throw a
        if r then
          exec P n step
          exec P n (.while c body step)
  | _ + 1, .brk => throw .brk
  | _ + 1, .cont => throw .cont
  | _ + 1, .ret none => throw (.ret .null)
  | n + 1, .ret (some e) => do throw (.ret (← eval P n e))
  | _ + 1, .throw cls => throwExn cls

def execList (P : Program) : Nat → List Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure ()
  | n + 1, s :: ss => do
      exec P n s
      execList P n ss

end

/-! ## Running a method on deep values

Arguments and results cross the boundary as `Tree`s, values without references.
An argument of type `List<Long>` is a fresh `ArrayList` (the oracle passes
`new ArrayList<>(...)`); a result list is rendered by its elements, a record by
its class and components. -/

inductive Tree where
  | int (z : Int)
  | bool (b : Bool)
  | null
  | list (ts : List Tree)
  | record (cls : String) (ts : List Tree)
  /-- A `SubList` view invalidated by a structural change of its root: rendering
  it (iterating it) throws `ConcurrentModificationException`. -/
  | stale
  deriving Repr, Inhabited

mutual
/-- Structural equality, by structural recursion (so the kernel evaluates it). -/
def Tree.beq : Tree → Tree → Bool
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .null, .null => true
  | .list as, .list bs => Tree.beqList as bs
  | .record c as, .record d bs => c == d && Tree.beqList as bs
  | .stale, .stale => true
  | _, _ => false
def Tree.beqList : List Tree → List Tree → Bool
  | [], [] => true
  | a :: as, b :: bs => Tree.beq a b && Tree.beqList as bs
  | _, _ => false
end

instance : BEq Tree := ⟨Tree.beq⟩

/-- A list element (a `Long` or `null`). -/
def elemOf : Tree → M Val
  | .int z => pure (.long z)
  | .null => pure .null
  | _ => throw (.stuck "list argument element outside Long")

/-- An argument of parameter type `ty`; integers outside the type's range are
refused (the drivers never pass them). -/
def argOf : Ty → Tree → M Val
  | .int, .int z => if wrap32 z == z then pure (.int z) else throw (.stuck "int argument out of range")
  | .long, .int z => if wrap64 z == z then pure (.long z) else throw (.stuck "long argument out of range")
  | .bool, .bool b => pure (.bool b)
  | .boxLong, .null => pure .null
  | .boxLong, .int z => if wrap64 z == z then pure (.long z) else throw (.stuck "Long argument out of range")
  | .list, .list ts => do
      let vs ← ts.mapM elemOf
      alloc (.alist vs 0)
  | .list, .null => pure .null
  | .record _, .null => pure .null
  | _, _ => throw (.stuck "argument does not match the parameter type")

/-- The tree a value denotes in heap `h`; `none` if fuel runs out (the slice
builds no cyclic structure: lists hold `Long`s, records are built from existing
values). An invalidated view is `.stale`. -/
def deref (h : Heap) : Nat → Val → Option Tree
  | 0, _ => none
  | _ + 1, .int z | _ + 1, .long z => some (.int z)
  | _ + 1, .bool b => some (.bool b)
  | _ + 1, .null => some .null
  | n + 1, .ref a => do
      match ← h[a]? with
      | .alist es _ => (es.mapM (deref h n)).map .list
      | .sub r _ off sz m =>
          match h[r]? with
          | some (.alist es rm) =>
              if rm == m then ((es.drop off).take sz |>.mapM (deref h n)).map .list else some .stale
          | _ => none
      | .record c fs => (fs.mapM (deref h n)).map (.record c)

/-- Run `f` on `args` with `fuel`: the result as a tree, or the abrupt end. -/
def run (P : Program) (fuel : Nat) (f : String) (args : List Tree) : Except Abrupt Tree :=
  let (r, s) := ((do
      let some fn := P.lookup f | throw (.stuck s!"unknown method {f}")
      if fn.params.length != args.length then throw (.stuck s!"arity of {f}")
      let vs ← (fn.params.zip args).mapM fun ((_, ty), t) => argOf ty t
      callFunc P fuel f vs) : M Val).run.run {}
  match r with
  | .error e => .error e
  | .ok v => match deref s.heap fuel v with
    | some o => .ok o
    | none => .error .outOfFuel

end Java
