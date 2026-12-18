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

/-
  LHL core: TRUSTED; NEVER EDIT TO MAKE A PROOF PASS.

  Syntax, states, expression evaluation, the big-step semantics with
  faults, specifications (`Spec`/`Holds` for programs; `Contract`/
  `ProcHolds` for procedures, over a call's `InitialState`).  Definitions
  only: no theorem lives here.

  The semantics is total on every program: an undeclared local reads 0,
  an undeclared global is an arbitrary entry value, an undeclared array
  has length 0, a call of an undefined name faults.  Well-formedness
  (`LHL/Wf.lean`) is therefore not trusted: it is the hygiene check the
  benchmark generators apply, and no definition here depends on it.

  This file is the trusted computing base: changing it changes what
  every benchmark verdict means.  A change is a design decision,
  reviewed as such (`docs/LANGUAGE.md` records each one).

  Every value is an `Int`.  Identifiers have distinct types, so every
  reference states which store it targets: `Var` (local scalar), `GVar`
  (global scalar), `GAVar` (global array).  Arrays exist only in the
  global state.  Bit-vector operations carry their width and compute
  through Lean's `BitVec`.
-/

namespace LHL

/-! ## Identifiers -/

/-- A local scalar: a parameter or a local of the running procedure. -/
structure Var where
  name : String
  deriving DecidableEq, Repr, Inhabited

/-- A global scalar. -/
structure GVar where
  name : String
  deriving DecidableEq, Repr, Inhabited

/-- A global array. -/
structure GAVar where
  name : String
  deriving DecidableEq, Repr, Inhabited

/-- A procedure name. -/
structure PName where
  name : String
  deriving DecidableEq, Repr, Inhabited

/-! ## Faults -/

/-- Runtime faults.  Any fault falsifies `Holds` and `ProcHolds`; the
    kind is kept for diagnostics. -/
inductive Fault where
  | divisionByZero
  | moduloByZero
  | readOutOfBounds
  | writeOutOfBounds
  | assertionFailed
  /-- `x := call p(…)` where `p` exited without a value. -/
  | noReturnValue
  /-- A call of a name the procedure table does not define. -/
  | undefinedProcedure
  deriving DecidableEq, Repr, Inhabited

/-! ## Operators and their meaning -/

/-- Unbounded integer operators. -/
inductive IntBinOp where
  | add | sub | mul
  /-- Euclidean division (Lean's `Int` `/`): `-7 / 2 = -4`. -/
  | div
  /-- Euclidean remainder (Lean's `Int` `%`): `-7 % 2 = 1`, never negative. -/
  | mod
  deriving DecidableEq, Repr, Inhabited

inductive IntUnOp where
  | neg
  deriving DecidableEq, Repr, Inhabited

inductive IntCmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr, Inhabited

/-- Bit-vector unary operators: two's-complement negation, bitwise not. -/
inductive BvUnOp where
  | neg | not
  deriving DecidableEq, Repr, Inhabited

/-- Bit-vector binary operators.  `udiv/urem` are unsigned, `sdiv/srem`
    signed and truncating (C's `/` and `%`); `shl/lshr/ashr` shift by
    the unsigned reading of the right operand. -/
inductive BvBinOp where
  | add | sub | mul
  | udiv | urem | sdiv | srem
  | and | or | xor
  | shl | lshr | ashr
  deriving DecidableEq, Repr, Inhabited

/-- Bit-vector comparisons: `u*` unsigned, `s*` signed. -/
inductive BvCmpOp where
  | eq | ne
  | ult | ule | ugt | uge
  | slt | sle | sgt | sge
  deriving DecidableEq, Repr, Inhabited

def IntBinOp.apply : IntBinOp → Int → Int → Except Fault Int
  | .add, a, b => .ok (a + b)
  | .sub, a, b => .ok (a - b)
  | .mul, a, b => .ok (a * b)
  | .div, a, b => if b = 0 then .error .divisionByZero else .ok (a / b)
  | .mod, a, b => if b = 0 then .error .moduloByZero else .ok (a % b)

def IntUnOp.apply : IntUnOp → Int → Int
  | .neg, a => -a

def IntCmpOp.apply : IntCmpOp → Int → Int → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

/-- The unsigned reading of a `w`-bit vector, as a value: in `[0, 2^w)`. -/
def BV.val {w : Nat} (x : BitVec w) : Int := (x.toNat : Int)

/-- A value read as a `w`-bit vector: two's complement, modulo `2^w`. -/
def BV.ofVal (w : Nat) (v : Int) : BitVec w := BitVec.ofInt w v

def BvUnOp.apply (w : Nat) : BvUnOp → Int → Int
  | .neg, a => BV.val (-(BV.ofVal w a))
  | .not, a => BV.val (~~~(BV.ofVal w a))

/-- The only place where a bit-vector operation can fault: division and
    remainder by zero.  Everything else wraps around (shifts by `≥ w`
    give `0` or the sign fill; `sdiv` of `-2^(w-1)` by `-1` wraps).
    `docs/LANGUAGE.md` (L6) says how to make other cases faults. -/
def BvBinOp.apply (w : Nat) (op : BvBinOp) (a b : Int) : Except Fault Int :=
  let x := BV.ofVal w a
  let y := BV.ofVal w b
  match op with
  | .add => .ok (BV.val (x + y))
  | .sub => .ok (BV.val (x - y))
  | .mul => .ok (BV.val (x * y))
  | .udiv => if y = 0 then .error .divisionByZero else .ok (BV.val (x.udiv y))
  | .urem => if y = 0 then .error .moduloByZero else .ok (BV.val (x.umod y))
  | .sdiv => if y = 0 then .error .divisionByZero else .ok (BV.val (x.sdiv y))
  | .srem => if y = 0 then .error .moduloByZero else .ok (BV.val (x.srem y))
  | .and => .ok (BV.val (x &&& y))
  | .or => .ok (BV.val (x ||| y))
  | .xor => .ok (BV.val (x ^^^ y))
  | .shl => .ok (BV.val (x <<< y.toNat))
  | .lshr => .ok (BV.val (x >>> y.toNat))
  | .ashr => .ok (BV.val (x.sshiftRight y.toNat))

def BvCmpOp.apply (w : Nat) (op : BvCmpOp) (a b : Int) : Bool :=
  let x := BV.ofVal w a
  let y := BV.ofVal w b
  match op with
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)
  | .ult => x.ult y
  | .ule => x.ule y
  | .ugt => y.ult x
  | .uge => y.ule x
  | .slt => x.slt y
  | .sle => x.sle y
  | .sgt => y.slt x
  | .sge => y.sle x

/-! ## Syntax -/

/-- Integer expressions. -/
inductive Expr where
  | lit (n : Int)
  | lvar (x : Var)
  | gvar (gx : GVar)
  /-- `ga[idx]`; faults `readOutOfBounds` outside `[0, length)`. -/
  | aread (ga : GAVar) (idx : Expr)
  | intBinop (op : IntBinOp) (e₁ e₂ : Expr)
  | intUnop (op : IntUnOp) (e : Expr)
  /-- `n mod 2^w`. -/
  | bvLit (w : Nat) (n : Int)
  /-- Unsigned reading at width `w`: `v mod 2^w` (C's `(uintW_t) v`). -/
  | bvCast (w : Nat) (e : Expr)
  /-- Signed reading at width `w`, in `[-2^(w-1), 2^(w-1))` (C's `(intW_t) v`). -/
  | bvSCast (w : Nat) (e : Expr)
  | bvUnop (w : Nat) (op : BvUnOp) (e : Expr)
  | bvBinop (w : Nat) (op : BvBinOp) (e₁ e₂ : Expr)
  deriving DecidableEq, Repr, Inhabited

/-- Boolean expressions; `and` and `or` short-circuit. -/
inductive BExpr where
  | tt
  | ff
  | intCmp (op : IntCmpOp) (e₁ e₂ : Expr)
  | bvCmp (w : Nat) (op : BvCmpOp) (e₁ e₂ : Expr)
  | not (b : BExpr)
  | and (b₁ b₂ : BExpr)
  | or (b₁ b₂ : BExpr)
  deriving DecidableEq, Repr, Inhabited

/-- Commands. -/
inductive Cmd where
  | skip
  | lassign (x : Var) (e : Expr)
  | gassign (gx : GVar) (e : Expr)
  /-- `ga[idx] := val`; faults `writeOutOfBounds` outside `[0, length)`. -/
  | store (ga : GAVar) (idx val : Expr)
  /-- `x` takes any integer. -/
  | havocL (x : Var)
  | havocG (gx : GVar)
  /-- Faults `assertionFailed` when `b` is false. -/
  | assert (b : BExpr)
  /-- Discards the execution when `b` is false. -/
  | assume (b : BExpr)
  /-- Leave the procedure without a value. -/
  | ret
  /-- Leave the procedure with the value of `e`. -/
  | retv (e : Expr)
  /-- Call `p`, discarding any returned value. -/
  | call (p : PName) (args : List Expr)
  /-- `x := p(args)`: faults `noReturnValue` if `p` exits without a value. -/
  | lcall (x : Var) (p : PName) (args : List Expr)
  | seq (c₁ c₂ : Cmd)
  | ite (b : BExpr) (c₁ c₂ : Cmd)
  | whileDo (b : BExpr) (c : Cmd)
  deriving DecidableEq, Repr, Inhabited

/-- A procedure: parameters, locals, body.  Locals start at `0`. -/
structure Proc where
  params : List Var
  locals : List Var
  body : Cmd
  deriving DecidableEq, Repr, Inhabited

/-- A program: global scalars, global arrays with their size expressions,
    procedures by name, and the entry point (no parameters). -/
structure Program where
  ints : List GVar
  arrays : List (GAVar × Expr)
  procs : List (PName × Proc)
  main : PName
  deriving DecidableEq, Repr, Inhabited

/-- A procedure table, by name. -/
abbrev ProcTable := PName → Option Proc

/-- First declaration wins (`WfProgram`, untrusted, forbids duplicates). -/
def findProc : List (PName × Proc) → PName → Option Proc
  | [], _ => none
  | (p', proc) :: t, p => if p' = p then some proc else findProc t p

def findSize : List (GAVar × Expr) → GAVar → Option Expr
  | [], _ => none
  | (a', e) :: t, a => if a' = a then some e else findSize t a

/-- The table of a list of procedures. -/
def tableOf (procs : List (PName × Proc)) : ProcTable :=
  fun p => findProc procs p

def Program.table (prog : Program) : ProcTable :=
  tableOf prog.procs

/-! ## States -/

/-- Pointwise function update. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) : α → β :=
  fun x => if x = a then v else f x

/-- Global scalars and arrays.  An undeclared array is empty. -/
structure GlobalState where
  vars : GVar → Int
  arrs : GAVar → List Int

/-- A full state `⟨γ, λ⟩`: the global state and the running procedure's
    locals (parameters included). -/
structure State where
  glob : GlobalState
  loc : Var → Int

def State.updLocal (σ : State) (x : Var) (v : Int) : State :=
  { σ with loc := upd σ.loc x v }

def State.updGVar (σ : State) (gx : GVar) (v : Int) : State :=
  { σ with glob := { σ.glob with vars := upd σ.glob.vars gx v } }

def State.updArr (σ : State) (ga : GAVar) (arr : List Int) : State :=
  { σ with glob := { σ.glob with arrs := upd σ.glob.arrs ga arr } }

/-- Bind parameters to argument values over an all-zero local state;
    locals (and parameters without a value) read `0`. -/
def assignParams : List Var → List Int → (Var → Int)
  | [], _ => fun _ => 0
  | _, [] => fun _ => 0
  | x :: xs, v :: vs => upd (assignParams xs vs) x v

/-- The state a callee starts in: the caller's globals and a fresh local
    state with the parameters bound to the argument values. -/
def calleeEntry (γ : GlobalState) (proc : Proc) (vs : List Int) : State :=
  { glob := γ, loc := assignParams proc.params vs }

/-! ## Expression evaluation: a value or a fault, left to right -/

def evalExpr : Expr → State → Except Fault Int
  | .lit n, _ => .ok n
  | .lvar x, σ => .ok (σ.loc x)
  | .gvar gx, σ => .ok (σ.glob.vars gx)
  | .aread ga idx, σ =>
      match evalExpr idx σ with
      | .error k => .error k
      | .ok i =>
          if 0 ≤ i then
            match (σ.glob.arrs ga)[i.toNat]? with
            | some v => .ok v
            | none => .error .readOutOfBounds
          else .error .readOutOfBounds
  | .intBinop op e₁ e₂, σ =>
      match evalExpr e₁ σ with
      | .error k => .error k
      | .ok v₁ =>
          match evalExpr e₂ σ with
          | .error k => .error k
          | .ok v₂ => op.apply v₁ v₂
  | .intUnop op e, σ =>
      match evalExpr e σ with
      | .error k => .error k
      | .ok v => .ok (op.apply v)
  | .bvLit w n, _ => .ok (BV.val (BV.ofVal w n))
  | .bvCast w e, σ =>
      match evalExpr e σ with
      | .error k => .error k
      | .ok v => .ok (BV.val (BV.ofVal w v))
  | .bvSCast w e, σ =>
      match evalExpr e σ with
      | .error k => .error k
      | .ok v => .ok (BV.ofVal w v).toInt
  | .bvUnop w op e, σ =>
      match evalExpr e σ with
      | .error k => .error k
      | .ok v => .ok (op.apply w v)
  | .bvBinop w op e₁ e₂, σ =>
      match evalExpr e₁ σ with
      | .error k => .error k
      | .ok v₁ =>
          match evalExpr e₂ σ with
          | .error k => .error k
          | .ok v₂ => op.apply w v₁ v₂

def evalBExpr : BExpr → State → Except Fault Bool
  | .tt, _ => .ok true
  | .ff, _ => .ok false
  | .intCmp op e₁ e₂, σ =>
      match evalExpr e₁ σ with
      | .error k => .error k
      | .ok v₁ =>
          match evalExpr e₂ σ with
          | .error k => .error k
          | .ok v₂ => .ok (op.apply v₁ v₂)
  | .bvCmp w op e₁ e₂, σ =>
      match evalExpr e₁ σ with
      | .error k => .error k
      | .ok v₁ =>
          match evalExpr e₂ σ with
          | .error k => .error k
          | .ok v₂ => .ok (op.apply w v₁ v₂)
  | .not b, σ =>
      match evalBExpr b σ with
      | .error k => .error k
      | .ok bv => .ok (!bv)
  | .and b₁ b₂, σ =>
      match evalBExpr b₁ σ with
      | .error k => .error k
      | .ok false => .ok false
      | .ok true => evalBExpr b₂ σ
  | .or b₁ b₂, σ =>
      match evalBExpr b₁ σ with
      | .error k => .error k
      | .ok true => .ok true
      | .ok false => evalBExpr b₂ σ

/-- Arguments, left to right; the first fault wins. -/
def evalArgs : List Expr → State → Except Fault (List Int)
  | [], _ => .ok []
  | e :: es, σ =>
      match evalExpr e σ with
      | .error k => .error k
      | .ok v =>
          match evalArgs es σ with
          | .error k => .error k
          | .ok vs => .ok (v :: vs)

/-! ## Exits and the big-step semantics -/

/-- A non-faulting exit: falling off the end, or returning with an
    optional value.  Postconditions range over `Exit`, so a fault can
    never satisfy one. -/
inductive Exit where
  | ok (σ : State)
  | ret (mv : Option Int) (σ : State)

def Exit.state : Exit → State
  | .ok σ => σ
  | .ret _ σ => σ

def Exit.retVal : Exit → Option Int
  | .ok _ => none
  | .ret mv _ => mv

/-- `BigStep F c σ o`: running `c` from `σ`, with procedure table `F`,
    terminates with `o` (an exit, or a fault).  Faults propagate;
    `assume` of a false guard has no derivation; a call runs the body
    from `calleeEntry` and resumes with the callee's globals and the
    caller's locals. -/
inductive BigStep (F : ProcTable) : Cmd → State → Except Fault Exit → Prop where
  | skip {σ} :
      BigStep F .skip σ (.ok (.ok σ))
  | lassign_ok {x e σ v} :
      evalExpr e σ = .ok v →
      BigStep F (.lassign x e) σ (.ok (.ok (σ.updLocal x v)))
  | lassign_err {x e σ k} :
      evalExpr e σ = .error k →
      BigStep F (.lassign x e) σ (.error k)
  | gassign_ok {gx e σ v} :
      evalExpr e σ = .ok v →
      BigStep F (.gassign gx e) σ (.ok (.ok (σ.updGVar gx v)))
  | gassign_err {gx e σ k} :
      evalExpr e σ = .error k →
      BigStep F (.gassign gx e) σ (.error k)
  | store_ok {ga idx val σ i v} :
      evalExpr idx σ = .ok i →
      evalExpr val σ = .ok v →
      0 ≤ i →
      i.toNat < (σ.glob.arrs ga).length →
      BigStep F (.store ga idx val) σ
        (.ok (.ok (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))))
  | store_oob {ga idx val σ i v} :
      evalExpr idx σ = .ok i →
      evalExpr val σ = .ok v →
      ¬ (0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length) →
      BigStep F (.store ga idx val) σ (.error .writeOutOfBounds)
  | store_err_idx {ga idx val σ k} :
      evalExpr idx σ = .error k →
      BigStep F (.store ga idx val) σ (.error k)
  | store_err_val {ga idx val σ i k} :
      evalExpr idx σ = .ok i →
      evalExpr val σ = .error k →
      BigStep F (.store ga idx val) σ (.error k)
  | havocL {x σ} (v : Int) :
      BigStep F (.havocL x) σ (.ok (.ok (σ.updLocal x v)))
  | havocG {gx σ} (v : Int) :
      BigStep F (.havocG gx) σ (.ok (.ok (σ.updGVar gx v)))
  | assert_ok {b σ} :
      evalBExpr b σ = .ok true →
      BigStep F (.assert b) σ (.ok (.ok σ))
  | assert_false {b σ} :
      evalBExpr b σ = .ok false →
      BigStep F (.assert b) σ (.error .assertionFailed)
  | assert_err {b σ k} :
      evalBExpr b σ = .error k →
      BigStep F (.assert b) σ (.error k)
  | assume_ok {b σ} :
      evalBExpr b σ = .ok true →
      BigStep F (.assume b) σ (.ok (.ok σ))
  | assume_err {b σ k} :
      evalBExpr b σ = .error k →
      BigStep F (.assume b) σ (.error k)
  | ret {σ} :
      BigStep F .ret σ (.ok (.ret none σ))
  | retv_ok {e σ v} :
      evalExpr e σ = .ok v →
      BigStep F (.retv e) σ (.ok (.ret (some v) σ))
  | retv_err {e σ k} :
      evalExpr e σ = .error k →
      BigStep F (.retv e) σ (.error k)
  | call_err_args {p args σ k} :
      evalArgs args σ = .error k →
      BigStep F (.call p args) σ (.error k)
  | call_undef {p args σ vs} :
      evalArgs args σ = .ok vs →
      F p = none →
      BigStep F (.call p args) σ (.error .undefinedProcedure)
  | call_err_body {p args σ vs proc k} :
      evalArgs args σ = .ok vs →
      F p = some proc →
      BigStep F proc.body (calleeEntry σ.glob proc vs) (.error k) →
      BigStep F (.call p args) σ (.error k)
  | call_ok {p args σ vs proc e} :
      evalArgs args σ = .ok vs →
      F p = some proc →
      BigStep F proc.body (calleeEntry σ.glob proc vs) (.ok e) →
      BigStep F (.call p args) σ
        (.ok (.ok { glob := e.state.glob, loc := σ.loc }))
  | lcall_err_args {x p args σ k} :
      evalArgs args σ = .error k →
      BigStep F (.lcall x p args) σ (.error k)
  | lcall_undef {x p args σ vs} :
      evalArgs args σ = .ok vs →
      F p = none →
      BigStep F (.lcall x p args) σ (.error .undefinedProcedure)
  | lcall_err_body {x p args σ vs proc k} :
      evalArgs args σ = .ok vs →
      F p = some proc →
      BigStep F proc.body (calleeEntry σ.glob proc vs) (.error k) →
      BigStep F (.lcall x p args) σ (.error k)
  | lcall_ok {x p args σ vs proc σ' v} :
      evalArgs args σ = .ok vs →
      F p = some proc →
      BigStep F proc.body (calleeEntry σ.glob proc vs) (.ok (.ret (some v) σ')) →
      BigStep F (.lcall x p args) σ
        (.ok (.ok { glob := σ'.glob, loc := upd σ.loc x v }))
  | lcall_noval {x p args σ vs proc e} :
      evalArgs args σ = .ok vs →
      F p = some proc →
      BigStep F proc.body (calleeEntry σ.glob proc vs) (.ok e) →
      e.retVal = none →
      BigStep F (.lcall x p args) σ (.error .noReturnValue)
  | seq_err {c₁ c₂ σ k} :
      BigStep F c₁ σ (.error k) →
      BigStep F (.seq c₁ c₂) σ (.error k)
  | seq_ret {c₁ c₂ σ mv σ'} :
      BigStep F c₁ σ (.ok (.ret mv σ')) →
      BigStep F (.seq c₁ c₂) σ (.ok (.ret mv σ'))
  | seq_ok {c₁ c₂ σ σ' o} :
      BigStep F c₁ σ (.ok (.ok σ')) →
      BigStep F c₂ σ' o →
      BigStep F (.seq c₁ c₂) σ o
  | ite_err {b c₁ c₂ σ k} :
      evalBExpr b σ = .error k →
      BigStep F (.ite b c₁ c₂) σ (.error k)
  | ite_true {b c₁ c₂ σ o} :
      evalBExpr b σ = .ok true →
      BigStep F c₁ σ o →
      BigStep F (.ite b c₁ c₂) σ o
  | ite_false {b c₁ c₂ σ o} :
      evalBExpr b σ = .ok false →
      BigStep F c₂ σ o →
      BigStep F (.ite b c₁ c₂) σ o
  | while_err {b c σ k} :
      evalBExpr b σ = .error k →
      BigStep F (.whileDo b c) σ (.error k)
  | while_false {b c σ} :
      evalBExpr b σ = .ok false →
      BigStep F (.whileDo b c) σ (.ok (.ok σ))
  | while_true_ok {b c σ σ' o} :
      evalBExpr b σ = .ok true →
      BigStep F c σ (.ok (.ok σ')) →
      BigStep F (.whileDo b c) σ' o →
      BigStep F (.whileDo b c) σ o
  | while_true_ret {b c σ mv σ'} :
      evalBExpr b σ = .ok true →
      BigStep F c σ (.ok (.ret mv σ')) →
      BigStep F (.whileDo b c) σ (.ok (.ret mv σ'))
  | while_true_err {b c σ k} :
      evalBExpr b σ = .ok true →
      BigStep F c σ (.error k) →
      BigStep F (.whileDo b c) σ (.error k)

/-! ## Specifications of programs -/

/-- A predicate on one state.  Shallow: any Lean proposition. -/
abbrev Assn := State → Prop

/-- A program specification: a precondition on the entry state, and a
    postcondition relating the entry state to the exit of `main`. -/
structure Spec where
  pre : Assn
  post : State → Exit → Prop

/-- No execution of `c` from `σ` faults, and every exit it reaches
    satisfies `Q`. -/
def Safe (F : ProcTable) (c : Cmd) (σ : State) (Q : Exit → Prop) : Prop :=
  ∀ o, BigStep F c σ o → ∃ e, o = .ok e ∧ Q e

/-- An entry state of a program: locals all zero, global scalars
    arbitrary, and each declared array with arbitrary contents and the
    length its size expression evaluates to in those globals (a size
    that faults, or is negative, gives an empty array).  Undeclared arrays are empty. -/
def IsEntryState (prog : Program) (σ : State) : Prop :=
  ∃ (gv : GVar → Int) (contents : GAVar → List Int),
    σ = { glob := { vars := gv, arrs := contents }, loc := fun _ => 0 } ∧
    ∀ ga, (contents ga).length =
      match findSize prog.arrays ga with
      | some e =>
          match evalExpr e σ with
          | .ok v => v.toNat
          | .error _ => 0
      | none => 0

/-- `Holds s prog`: `main` exists, and from every entry state the
    precondition admits, no execution of `main` faults and every
    terminating one ends in an exit the postcondition relates to the
    entry state. -/
def Holds (s : Spec) (prog : Program) : Prop :=
  ∃ proc, findProc prog.procs prog.main = some proc ∧
    ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
      Safe prog.table proc.body σ₀ (s.post σ₀)

/-! ## Specifications of procedures -/

/-- The initial state of a call, as a contract sees it: the caller's
    globals and the argument values.  With the callee's parameter list
    it determines the callee's entry state (`calleeEntry`). -/
abbrev InitialState := GlobalState × List Int

/-- A procedure contract: a precondition on the initial state `i` of a
    call, and a postcondition relating `i` to the callee's exit (its
    final globals are `e.state.glob`, its value `e.retVal`). -/
structure Contract where
  pre : InitialState → Prop
  post : InitialState → Exit → Prop

/-- `ProcHolds c F p`: `p` is in `F`, and every call of `p` with the
    declared number of arguments, from an initial state the precondition
    admits, runs its body without fault to exits the postcondition
    relates to that initial state. -/
def ProcHolds (c : Contract) (F : ProcTable) (p : PName) : Prop :=
  ∃ proc, F p = some proc ∧
    ∀ i : InitialState, i.2.length = proc.params.length → c.pre i →
      Safe F proc.body (calleeEntry i.1 proc i.2) (c.post i)

/-- The contract of a function returning a value: it must leave by
    `retv`; `post i v γ'` relates the initial state `i`, the value `v`
    and the final globals `γ'`. -/
def Contract.returning (pre : InitialState → Prop)
    (post : InitialState → Int → GlobalState → Prop) : Contract where
  pre := pre
  post := fun i e =>
    match e with
    | .ret (some v) σ => post i v σ.glob
    | _ => False

/-- The contract of a void function: it must fall off its end or leave
    by `ret`; `post i γ'` relates the initial state `i` and the final
    globals `γ'`. -/
def Contract.void (pre : InitialState → Prop)
    (post : InitialState → GlobalState → Prop) : Contract where
  pre := pre
  post := fun i e =>
    match e with
    | .ok σ => post i σ.glob
    | .ret none σ => post i σ.glob
    | .ret (some _) _ => False

end LHL
