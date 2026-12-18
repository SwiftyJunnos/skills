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

public import Core.Syntax

/-!
# The interpreter: the definition of the C++ slice's semantics

The interpreter is the definition of the semantics; there is no separate
relational one. Structurally recursive on fuel, like LeanifiedHL's `runP`, so
the kernel can run it and a refutation is a computation. Every function spends
one unit per call of itself; fuel bounds the recursion, not the program.

Nondeterminism (unordered iteration, a crashing-or-continuing `CHECK`, the
library's `std::sort`) reads an oracle `Nat → Nat`, one value per choice point,
in execution order. "The program can produce `o`" is `∃ oracle, run … = o`.
-/

@[expose] public section

namespace Cxx

/-- How a computation ends other than by producing a value. -/
inductive Abrupt where
  | brk
  | cont
  | ret (v : Val)
  /-- A crash: a failed `CHECK` that crashes, `abort`, `exit`. -/
  | fault (what : String)
  /-- A C++ exception in flight (`what`: its type, see `exnStd`): a `throw`, or
  one the library or the environment throws. `catch (...)` stops it, a
  `catch (const std::exception&)` one whose type derives from `std::exception`;
  uncaught, it terminates the program as a crash does. -/
  | exn (what : String)
  /-- Undefined behaviour (A3). -/
  | ub (why : String)
  /-- Outside the slice, or ill-typed: never reached by an accepted program
  (the totality metatheorem). -/
  | stuck (why : String)
  | outOfFuel
  deriving Repr, BEq, Inhabited

/-- A ghost event: a call of a designated environment function (`slice.json`
`environment`, `"event": true`), its arguments, and its result (`none` if the
call ended abruptly). -/
structure Event where
  name : String
  args : List Val
  result : Option Val
  deriving Repr, Inhabited

structure St where
  locals : List (Nat × Val) := []
  /-- Locals declared without an initialiser and not yet assigned. -/
  uninit : List Nat := []
  /-- Choice points consumed so far. -/
  tick : Nat := 0
  /-- Ghost: the designated environment calls so far, oldest first. Appended
  only by `callEnv` (`Core.Env`); nothing in the interpreter, the library
  models or an environment function reads it, so no outcome depends on it
  (`Proofs.Erasure`). -/
  events : List Event := []
  /-- The closures the environment holds: every closure value
  (`.record "$closure" [key, captures...]`) handed to it so far in the run, in
  hand-off order. Not a frame's: a call neither saves nor restores it. Written
  and read only by the library's `$held` models (`CxxLib.held`), through which
  a translation lets the environment run a held closure during any later
  environment call. -/
  held : List Val := []
  deriving Repr, Inhabited

/-- Whether an exception's type (`Abrupt.exn`'s `what`, its type tag) derives
from `std::exception`: unless the tag says `nonstd T`, it does. The frontend
admits a `throw` only of such a type (its tag is `throw T`, as is an
environment exception's rethrown after its out-arguments are copied back), the
library models throw only such types, and an environment model's exception is
one unless it is tagged `nonstd T` (that environment functions throw only such
types is a trust item of the properties that rely on it). -/
def exnStd (what : String) : Bool :=
  !(what.startsWith "nonstd " || what.startsWith "throw nonstd ")

abbrev M := ExceptT Abrupt (ReaderT (Nat → Nat) (StateM St))

/-- A nondeterministic choice among `n > 0` alternatives. -/
def choose (n : Nat) : M Nat := do
  let oracle ← read
  let s ← get
  set { s with tick := s.tick + 1 }
  pure (oracle s.tick % n)

/-- Library models (`lib/`), keyed by name. A model may fail, be undefined,
or choose. Environment functions have the narrower `EnvFn` (`Core.Env`). -/
abbrev Lib := String → List Val → M Val

def getLocal (x : Nat) : M Val := do
  let s ← get
  if s.uninit.contains x then throw (.ub "read of an uninitialised variable")
  match s.locals.lookup x with
  | some v => pure v
  | none => throw (.stuck s!"unbound local {x}")

def setLocal (x : Nat) (v : Val) : M Unit :=
  modify fun s =>
    { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }

def asInt : Val → M (IntKind × Int)
  | .int k z => pure (k, z)
  | v => throw (.stuck s!"expected an integer, got {repr v}")

def asBool : Val → M Bool
  | .bool b => pure b
  | v => throw (.stuck s!"expected a bool, got {repr v}")

def fieldOf (v : Val) (i : Nat) : M Val :=
  match v with
  | .record _ fs => match fs[i]? with
    | some f => pure f
    | none => throw (.stuck s!"no field {i}")
  | _ => throw (.stuck "field of a non-record")

def elemOf (v : Val) (i : Val) : M Val := do
  let (_, z) ← asInt i
  match v with
  | .seq _ vs =>
      if h : 0 ≤ z ∧ z.toNat < vs.length then pure vs[z.toNat]
      else throw (.ub "vector index out of range")
  | _ => throw (.stuck "index of a non-vector")

def setField (v : Val) (i : Nat) (f : Val) : M Val :=
  match v with
  | .record n fs => if i < fs.length then pure (.record n (fs.set i f))
                    else throw (.stuck s!"no field {i}")
  | _ => throw (.stuck "field of a non-record")

def setElem (v : Val) (i : Val) (e : Val) : M Val := do
  let (_, z) ← asInt i
  match v with
  | .seq t vs =>
      if 0 ≤ z ∧ z.toNat < vs.length then pure (.seq t (vs.set z.toNat e))
      else throw (.ub "vector index out of range")
  | _ => throw (.stuck "index of a non-vector")

def evalBin (op : BinOp) (a b : Val) : M Val := do
  let (k, x) ← asInt a
  let (k', y) ← asInt b
  if op != .shl && op != .shr && k != k' then
    throw (.stuck "binary operator on different kinds")
  match binop k op x y with
  | some z => pure (.int k z)
  | none => throw (.ub s!"{repr op} on {repr k}")

def evalCmp (op : CmpOp) (a b : Val) : M Val := do
  match Val.cmp a b with
  | none => throw (.stuck "comparison of incomparable values")
  | some o => pure <| .bool <| match op with
    | .lt => o == .lt
    | .le => o != .gt
    | .gt => o == .gt
    | .ge => o != .lt
    | .eq => o == .eq
    | .ne => o != .eq

/-- Pick a permutation of `xs` with the oracle (A11). -/
def permute {α} : Nat → List α → M (List α)
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure []
  | n + 1, x₀ :: xs₀ => do
      let xs := x₀ :: xs₀
      let i := (← choose xs.length) % xs.length
      let x := xs.getD i x₀
      let rest ← permute n (xs.eraseIdx i)
      pure (x :: rest)

/-- The elements a range-`for` visits, in order. A map's element is the
record `pair` of key and value. A byte string's element is each byte as a
`char` (`i8`, `-fsigned-char` on the pinned target), as `std::string::operator[]`
yields it. -/
def elements (fuel : Nat) : Val → M (List Val)
  | .seq _ vs => pure vs
  | .bytes bs => pure (bs.map fun b => .int .i8 (convert .i8 b.toNat))
  | .omap _ _ es => pure (es.map fun (k, v) => .record "pair" [k, v])
  | .umap _ _ es => permute fuel (es.map fun (k, v) => .record "pair" [k, v])
  | .uset _ es => permute fuel es
  | _ => throw (.stuck "range-for over a non-container")

mutual

def eval (P : Program) (L : Lib) : Nat → Expr → M Val
  | 0, _ => throw .outOfFuel
  | _ + 1, .lit v => pure v
  | _ + 1, .var x => getLocal x
  | n + 1, .field e i => do fieldOf (← eval P L n e) i
  | n + 1, .index e i => do
      let v ← eval P L n e
      let iv ← eval P L n i
      elemOf v iv
  | n + 1, .conv k e => do
      match ← eval P L n e with
      | .int _ z => pure (.int k (convert k z))
      | .bool b => pure (.int k (if b then 1 else 0))
      | _ => throw (.stuck "conversion of a non-integer")
  | n + 1, .toBool e => do
      match ← eval P L n e with
      | .int _ z => pure (.bool (z != 0))
      | .bool b => pure (.bool b)
      | _ => throw (.stuck "contextual conversion of a non-integer")
  | n + 1, .neg e => do
      let (k, z) ← asInt (← eval P L n e)
      match negate k z with
      | some r => pure (.int k r)
      | none => throw (.ub "negation overflow")
  | n + 1, .bnot e => do
      let (k, z) ← asInt (← eval P L n e)
      pure (.int k (complement k z))
  | n + 1, .lnot e => do pure (.bool !(← asBool (← eval P L n e)))
  | n + 1, .bin op e₁ e₂ => do
      let a ← eval P L n e₁
      let b ← eval P L n e₂
      evalBin op a b
  | n + 1, .cmp op e₁ e₂ => do
      let a ← eval P L n e₁
      let b ← eval P L n e₂
      evalCmp op a b
  | n + 1, .land e₁ e₂ => do
      if ← asBool (← eval P L n e₁) then pure (.bool (← asBool (← eval P L n e₂)))
      else pure (.bool false)
  | n + 1, .lor e₁ e₂ => do
      if ← asBool (← eval P L n e₁) then pure (.bool true)
      else pure (.bool (← asBool (← eval P L n e₂)))
  | n + 1, .cond c a b => do
      if ← asBool (← eval P L n c) then eval P L n a else eval P L n b
  | n + 1, .mkRecord name fs => do pure (.record name (← evalList P L n fs))
  | n + 1, .mkSeq t es => do pure (.seq t (← evalList P L n es))
  | n + 1, .mkOpt t e => do pure (.opt t (some (← eval P L n e)))
  | n + 1, .mkField t b e => do pure (.tfield t b (← eval P L n e))
  | n + 1, .call f args => do
      let vs ← evalList P L n args
      callFunc P L n f vs
  | n + 1, .lib f args => do
      let vs ← evalList P L n args
      L f vs

/-- Arguments left to right. C++ leaves most operand orders unspecified;
checker C7 admits only programs where at most one argument has effects, so
any order gives the same result. -/
def evalList (P : Program) (L : Lib) : Nat → List Expr → M (List Val)
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure []
  | n + 1, e :: es => do
      let v ← eval P L n e
      let vs ← evalList P L n es
      pure (v :: vs)

def callFunc (P : Program) (L : Lib) : Nat → String → List Val → M Val
  | 0, _, _ => throw .outOfFuel
  | n + 1, f, vs => do
      match P.lookup f with
      | none => throw (.stuck s!"unknown function {f}")
      | some fn =>
          if fn.params.length != vs.length then throw (.stuck s!"arity of {f}")
          let saved := (← get).locals
          let savedUninit := (← get).uninit
          modify fun s => { s with locals := fn.params.zip vs, uninit := [] }
          let r ← tryCatch (do exec P L n fn.body; pure Val.unit) fun
            | .ret v => pure v
            | .brk | .cont => throw (.stuck "break or continue outside a loop")
            -- An exception leaves the callee's frame: the caller's locals are
            -- back when a `catch (...)` in a caller runs.
            | .exn w => do
                modify fun s => { s with locals := saved, uninit := savedUninit }
                throw (.exn w)
            | a => throw a
          modify fun s => { s with locals := saved, uninit := savedUninit }
          pure r

def readPlace (P : Program) (L : Lib) : Nat → Place → M Val
  | 0, _ => throw .outOfFuel
  | _ + 1, .var x => getLocal x
  | n + 1, .field p i => do fieldOf (← readPlace P L n p) i
  | n + 1, .index p i => do
      let v ← readPlace P L n p
      let iv ← eval P L n i
      elemOf v iv

def writePlace (P : Program) (L : Lib) : Nat → Place → Val → M Unit
  | 0, _, _ => throw .outOfFuel
  | _ + 1, .var x, v => setLocal x v
  | n + 1, .field p i, v => do
      let r ← readPlace P L n p
      -- A field keeps its type: an integer of another kind means the
      -- translation lost a conversion (stuck, not a silent change of type).
      match ← fieldOf r i, v with
      | .int k _, .int k' _ => if k != k' then throw (.stuck "field assigned an integer of another kind")
      | _, _ => pure ()
      writePlace P L n p (← setField r i v)
  | n + 1, .index p i, v => do
      let iv ← eval P L n i
      let r ← readPlace P L n p
      writePlace P L n p (← setElem r iv v)

def exec (P : Program) (L : Lib) : Nat → Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, .skip => pure ()
  | n + 1, .decl x e => do setLocal x (← eval P L n e)
  | _ + 1, .declUninit x => modify fun s =>
      { s with locals := s.locals.filter (·.1 != x), uninit := x :: s.uninit.erase x }
  | n + 1, .assign p e => do
      let v ← eval P L n e
      writePlace P L n p v
  | n + 1, .mutate p f args => do
      let vs ← evalList P L n args
      let old ← readPlace P L n p
      writePlace P L n p (← L f (old :: vs))
  | n + 1, .eval e => do let _ ← eval P L n e
  | n + 1, .block ss => execList P L n ss
  | n + 1, .ite c t e => do
      if ← asBool (← eval P L n c) then exec P L n t else exec P L n e
  | n + 1, .loop c body step => do
      if ← asBool (← eval P L n c) then
        let r ← tryCatch (do exec P L n body; pure true) fun
          | .brk => pure false
          | .cont => pure true
          | a => throw a
        if r then
          exec P L n step
          exec P L n (.loop c body step)
  | n + 1, .doWhile body c => do
      let r ← tryCatch (do exec P L n body; pure true) fun
        | .brk => pure false
        | .cont => pure true
        | a => throw a
      if r then
        if ← asBool (← eval P L n c) then exec P L n (.doWhile body c)
  | n + 1, .forEach x e body => do
      let xs ← elements n (← eval P L n e)
      forEachLoop P L n x xs body
  | _ + 1, .brk => throw .brk
  | _ + 1, .cont => throw .cont
  | _ + 1, .ret none => throw (.ret .unit)
  | n + 1, .ret (some e) => do throw (.ret (← eval P L n e))
  | _ + 1, .fallOffEnd => throw (.ub "flowing off the end of a non-void function")
  | n + 1, .tryAll body h =>
      tryCatch (exec P L n body) fun
        | .exn _ => exec P L n h
        | a => throw a
  | n + 1, .tryStd x body h k =>
      tryCatch (exec P L n body) fun
        | .exn w =>
            if exnStd w then do
              setLocal x (.bytes w.toUTF8.toList)
              exec P L n h
            else match k with
              | some k => exec P L n k
              | none => throw (.exn w)
        | a => throw a
  | n + 1, .scope body cleanup => do
      let r ← tryCatch (do exec P L n body; pure none) fun
        | .ret v => pure (some (Abrupt.ret v))
        | .brk => pure (some .brk)
        | .cont => pure (some .cont)
        | .exn w => pure (some (.exn w))
        | a => throw a
      tryCatch (exec P L n cleanup) fun
        | .exn _ => throw (.fault "std::terminate")
        | a => throw a
      match r with
      | none => pure ()
      | some a => throw a
  | n + 1, .check c => do
      if !(← asBool (← eval P L n c)) then
        if (← choose 2) == 0 then throw (.fault "check failed")

def execList (P : Program) (L : Lib) : Nat → List Stmt → M Unit
  | 0, _ => throw .outOfFuel
  | _ + 1, [] => pure ()
  | n + 1, s :: ss => do
      exec P L n s
      execList P L n ss

def forEachLoop (P : Program) (L : Lib) : Nat → Nat → List Val → Stmt → M Unit
  | 0, _, _, _ => throw .outOfFuel
  | _ + 1, _, [], _ => pure ()
  | n + 1, x, v :: vs, body => do
      setLocal x v
      let r ← tryCatch (do exec P L n body; pure true) fun
        | .brk => pure false
        | .cont => pure true
        | a => throw a
      if r then forEachLoop P L n x vs body

end

/-- Run function `f` on `args` with `fuel`, library `L` and `oracle`. -/
def run (P : Program) (L : Lib) (fuel : Nat) (oracle : Nat → Nat) (f : String)
    (args : List Val) : Except Abrupt Val :=
  (((callFunc P L fuel f args).run).run oracle).run' {}

end Cxx
