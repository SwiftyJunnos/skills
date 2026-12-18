/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Loc
import SafeCompCert.CsemDirect.WP.Ints
import SafeCompCert.CsemDirect.WP.BOmega
import Lean.Elab.Tactic.Basic
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Tactic.AuxLemma

/-!
# `CsemWP`, part 12: the `csp_*` tactics

Proof automation for function bodies, on top of the rules of `WP/Loc.lean`:

* `csp_step` / `csp_steps`: one / all deterministic statement steps and value steps of the
  statement continuations (`det_*` of `WP/Steps.lean`), conditions included (`wp_val_if`,
  `wp_val_for`: the branch is a hypothesis); the loop heads are left to `wp_loop`;
* `csp_eval`: evaluation of a simple expression, its l-values and argument lists (`ev_*`,
  `lv_*`, `ev_loc`, `lv_loc`; facts the tactic cannot compute, e.g. loads from the caller's
  memory, are taken from the context);
* `csp_norm`: normalisation of the computed values (casts to `int`, comparisons);
* `csp_simple`: a whole simple expression in one step (`wp_simple` + `csp_eval` + `csp_norm`);
* `csp_set`, `csp_incr`, `csp_assignop`: assignment / `x++` / `x op= r` of a local
  (`wp_set_loc_at`, `wp_incr_loc_at`, `wp_assignop_loc_at`); the goal left is
  `∀ m', Loc … m' vs' → Wp …`; the primed versions also pass the store on;
* `csp_int`: `int` comparisons of computed values to `decide` on `Int` (`lt/le/ge/gt/eq/ne_repr32`,
  range conditions by `omega`);
* `csp_ret`: `return e;` (also `return <constant>;`) to the `Kstop` of the call (`wp_ret_loc`);
  the goal left is the postcondition for every final memory;
* `csp_call`: a call of a function whose specification is proved (`wp_call_ok`); the goals left
  are the precondition and the continuation.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert LocalStore

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat} {t : Trace} {k : Cont}
  {f : Function} {e : CEnv} {m : Mem}

/-! ## Rules for the tactics -/

/-- The test of a `for` loop, by cases on its boolean. -/
theorem wp_val_for {v : Val} {ty : CType} {b : Bool} {a2 : Expr} {a3 s : Statement}
    (hb : boolVal v ty m = some b)
    (h1 : b = true → Wp c Q n t (.State f s (.Kfor3 a2 a3 s k) e m))
    (h2 : b = false → Wp c Q n t (.State f .Sskip k e m)) :
    Wp c Q n t (.ExprState f (.Eval v ty) (.Kfor2 a2 a3 s k) e m) := by
  cases b
  · exact wp_det (det_val_for_false hb) (h2 rfl)
  · exact wp_det (det_val_for_true hb) (h1 rfl)

/-- The test of an `if`, by cases on its boolean. -/
theorem wp_val_if {v : Val} {ty : CType} {b : Bool} {s1 s2 : Statement}
    (hb : boolVal v ty m = some b)
    (h1 : b = true → Wp c Q n t (.State f s1 k e m))
    (h2 : b = false → Wp c Q n t (.State f s2 k e m)) :
    Wp c Q n t (.ExprState f (.Eval v ty) (.Kifthenelse s1 s2 k) e m) := by
  cases b
  · exact wp_det (det_val_if hb) (h2 rfl)
  · exact wp_det (det_val_if hb) (h1 rfl)

/-- The test of an `if` whose boolean is computed (a constant test, e.g. the `1` of a `||`). -/
theorem wp_val_if_cond {v : Val} {ty : CType} {b : Bool} {s1 s2 : Statement}
    (hb : boolVal v ty m = some b) (h : Wp c Q n t (.State f (cond b s1 s2) k e m)) :
    Wp c Q n t (.ExprState f (.Eval v ty) (.Kifthenelse s1 s2 k) e m) :=
  wp_val_if hb (fun hb => by subst hb; exact h) (fun hb => by subst hb; exact h)

/-- The test of a `while` loop, by cases on its boolean (review `csd-wp-review2`, S3). -/
theorem wp_val_while {v : Val} {ty : CType} {b : Bool} {x : Expr} {s : Statement}
    (hb : boolVal v ty m = some b)
    (h1 : b = true → Wp c Q n t (.State f s (.Kwhile2 x s k) e m))
    (h2 : b = false → Wp c Q n t (.State f .Sskip k e m)) :
    Wp c Q n t (.ExprState f (.Eval v ty) (.Kwhile1 x s k) e m) := by
  cases b
  · exact wp_det (det_val_while_false hb) (h2 rfl)
  · exact wp_det (det_val_while_true hb) (h1 rfl)

/-- The test of a `do … while` loop, by cases on its boolean (back to the loop head
`Sdowhile`, or out). -/
theorem wp_val_dowhile {v : Val} {ty : CType} {b : Bool} {x : Expr} {s : Statement}
    (hb : boolVal v ty m = some b)
    (h1 : b = true → Wp c Q n t (.State f (.Sdowhile x s) k e m))
    (h2 : b = false → Wp c Q n t (.State f .Sskip k e m)) :
    Wp c Q n t (.ExprState f (.Eval v ty) (.Kdowhile2 x s k) e m) := by
  cases b
  · exact wp_det (det_val_dowhile_false hb) (h2 rfl)
  · exact wp_det (det_val_dowhile_true hb) (h1 rfl)

/-- The selection of a `switch` (the case is computed from the scrutinee). -/
theorem wp_val_switch {v : Val} {ty : CType} {sl : LabeledStatements} {z : Int}
    (hz : semSwitchArg v ty = some z)
    (hw : Wp c Q n t (.State f (seqOfLabeledStatement (selectSwitch z sl)) (.Kswitch2 k) e m)) :
    Wp c Q n t (.ExprState f (.Eval v ty) (.Kswitch1 sl k) e m) :=
  wp_det (det_val_switch hz) hw

/-- **A call of a function proved against its specification**: the precondition at the call,
and the continuation for every result allowed by the postcondition (with the frame of the
caller's protected blocks). -/
theorem wp_call_ok {a : Expr} {C : Expr → Expr} {rf : Expr} {rargs : Exprlist} {ty : CType}
    {targs : List CType} {tres : CType} {cconv : CallingConvention} {vf : Val}
    {vargs : List Val} {fd : CFundefC} {sp : Spec.{u}}
    (hf : Exec.findRedex .RV a = some (C, .Ecall rf rargs ty))
    (hcl : classifyFun rf.typeof = .f targs tres cconv)
    (hrf : Cstrategy.EvalSimpleRvalue c.ge e m rf vf)
    (hargs : Cstrategy.EvalSimpleList c.ge e m rargs targs vargs)
    (hfd : Genv.findFunct c.ge.genvGenv vf = some fd)
    (hty : typeOfFundef fd = .Tfunction targs tres cconv)
    (hok : Transport.SpecOK c.S c.p fd (sp.full c.ge fd))
    (h : ∃ x, sp.Pre m vargs x ∧
      ∀ t₁ v m', sp.Post x vargs m t₁ v m' →
        Mem.UnchangedOn (fun b _ => protK (.Kcall f e C ty k) b) m m' →
        Wp c Q n (t ++ t₁) (.ExprState f (C (.Eval v ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) := by
  refine wp_call_at hf hcl hrf hargs hfd hty (wp_call_spec rfl (fun n _ => hok.toN n) ?_)
  obtain ⟨x, hpre, hk⟩ := h
  exact ⟨x, hpre, fun t₁ v m' hp hu => wp_return_to (hk t₁ v m' hp hu)⟩

/-- **A call of a function of the current table** (recursion): `wp_call_ok` with the callee's
contract taken from the context's hypotheses at the current index (`Ctx.ofTable`, `TableE`). -/
theorem wp_call_N {a : Expr} {C : Expr → Expr} {rf : Expr} {rargs : Exprlist} {ty : CType}
    {targs : List CType} {tres : CType} {cconv : CallingConvention} {vf : Val}
    {vargs : List Val} {fd : CFundefC} {sp : Spec.{u}}
    (hf : Exec.findRedex .RV a = some (C, .Ecall rf rargs ty))
    (hcl : classifyFun rf.typeof = .f targs tres cconv)
    (hrf : Cstrategy.EvalSimpleRvalue c.ge e m rf vf)
    (hargs : Cstrategy.EvalSimpleList c.ge e m rargs targs vargs)
    (hfd : Genv.findFunct c.ge.genvGenv vf = some fd)
    (hty : typeOfFundef fd = .Tfunction targs tres cconv)
    (hok : ∀ n, c.E n → Transport.SpecOKN c.S c.p n fd (sp.full c.ge fd))
    (h : ∃ x, sp.Pre m vargs x ∧
      ∀ t₁ v m', sp.Post x vargs m t₁ v m' →
        Mem.UnchangedOn (fun b _ => protK (.Kcall f e C ty k) b) m m' →
        Wp c Q n (t ++ t₁) (.ExprState f (C (.Eval v ty)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) := by
  refine wp_call_at hf hcl hrf hargs hfd hty (wp_call_spec rfl hok ?_)
  obtain ⟨x, hpre, hk⟩ := h
  exact ⟨x, hpre, fun t₁ v m' hp hu => wp_return_to (hk t₁ v m' hp hu)⟩

/-- The start of a `for` loop whose initialisation is an expression statement. -/
theorem det_for_start_do {S : ExtSpec} {ge : CGenv} {a1 a2 : Expr} {a3 s : Statement} :
    DetStep S ge (.State f (.Sfor (.Sdo a1) a2 a3 s) k e m) E0
      (.State f (.Sdo a1) (.Kseq (.Sfor .Sskip a2 a3 s) k) e m) :=
  det_for_start (by intro h; cases h)

/-! ## Evaluation lemmas with the access mode first (for `csp_eval`) -/

section
variable {ge : CGenv} {l : Expr} {ty : CType} {b : Block} {ofs : Ptrofs}

theorem ev_load_ {chunk : MemoryChunk} {v : Val} (hacc : accessMode ty = .By_value chunk)
    (hl : Cstrategy.EvalSimpleLvalue ge e m l b ofs .Full) (hty : ty = l.typeof)
    (hvol : typeIsVolatile ty = false) (hld : Mem.loadv chunk m (.Vptr b ofs) = some v) :
    Cstrategy.EvalSimpleRvalue ge e m (.Evalof l ty) v :=
  ev_load hl hty hacc hvol hld

theorem ev_ref_ (hacc : accessMode ty = .By_reference)
    (hl : Cstrategy.EvalSimpleLvalue ge e m l b ofs .Full) (hty : ty = l.typeof)
    (hvol : typeIsVolatile ty = false) :
    Cstrategy.EvalSimpleRvalue ge e m (.Evalof l ty) (.Vptr b ofs) :=
  ev_ref hl hty hacc hvol

theorem ev_copy_ (hacc : accessMode ty = .By_copy)
    (hl : Cstrategy.EvalSimpleLvalue ge e m l b ofs .Full) (hty : ty = l.typeof)
    (hvol : typeIsVolatile ty = false) :
    Cstrategy.EvalSimpleRvalue ge e m (.Evalof l ty) (.Vptr b ofs) :=
  ev_copy hl hty hacc hvol

end

/-! ## Normalisation lemmas -/

theorem castIntInt_I32 (sg : Signedness) (x : Wrd 32) : castIntInt .I32 sg x = x := rfl

theorem semCast_ofBool_bool (b : Bool) (sg : Signedness) (a : Attr) (m : Mem) :
    semCast (Val.ofBool b) (.Tint .I32 sg a) typeBool m = some (Val.ofBool b) := by
  cases b <;> rfl

theorem loadResult_int32 (x : Wrd 32) : Val.loadResult .Mint32 (.Vint x) = .Vint x := rfl

theorem loadResult_ptr (b : Block) (o : Ptrofs) :
    Val.loadResult MemoryChunk.Mptr (.Vptr b o) = .Vptr b o := rfl

theorem loadResult_int64_ptr (b : Block) (o : Ptrofs) :
    Val.loadResult .Mint64 (.Vptr b o) = .Vptr b o := rfl

/-! ## Tactics -/

/-! ## Guards of the `csp_*` tactics (performance only)

The alternatives of `csp_eval` and the rules of `csp_fact` are tried on every goal in turn, and most
of them fail; a failure is often expensive (unification of large terms, `whnf` of memories and of
list updates, the elaboration of `by omega` arguments).  The guards below skip an alternative before
trying it when its conclusion cannot match the goal (track `csp-perf`,
`docs/csemdirect/JOURNAL-csp-perf.md`).  They never add a way to close a goal: an alternative that
runs is run unchanged, in the same order.

* `Guard.distinct a b` (*certain*): `a` and `b` are not definitionally equal because their heads are
  different inductive types, or different constructors of a data type (not of a proposition: two
  proofs are always equal), possibly below the same inductive type or constructor, or different
  natural number literals, or two words `Wrd.repr w z₁`, `Wrd.repr w z₂` of literals with
  `z₁ ≢ z₂ (mod 2^w)` (different bit vectors), or a `∀` against an application of an inductive
  type.  Each side is first put in weak head normal form for reducible constants (abbreviations
  such as `Block`); no other unfolding is involved: both heads are then in weak head normal form
  (or, for the words, denote two different values).  `csp_assumption` also unfolds the
  definitions at the head of the goal and of a hypothesis type (`deepNorm`; before track
  compile-perf/wptac2, once for a hypothesis: `normHyp`).
* `Guard.clash goal concl` (*head-symbol guard*, used for the rules of `csp_fact` and the
  alternatives of `csp_eval`): `distinct goal concl`, or both are equations whose left-hand sides
  have different head constants, or the same head constant applied to arguments of which one pair is
  `distinct`.  A rule is skipped only when its syntax is `exact c …` / `apply c …` (also under
  parentheses, `;` and `first`) with `c` a global constant (not a local hypothesis) whose conclusion
  clashes with the goal; the goal must be an application of an inductive type (not a `∀`).

Track `cperf-wptac` (`docs/agents/compile-perf/wptac.md`) computes the same decisions faster and
extends them where they are certain:

* `clash`/`distinct` are evaluated on *skeletons* (`Skel`, `Summ`, `clashS`, `distinctS`): the
  conclusion of a rule is analysed once per process (`constSumm`, `instSumm` for an application to
  constants such as `findFunct_ptr fptr_swap`), the goal once per call;
* the rules of `csp_fact` are expanded once per set of rules in scope (`factCache`) and a `first`
  among them (or among the alternatives) is flattened into its alternatives, each guarded;
* goals whose head is a definition are unfolded (`deepNorm`): a goal that becomes an application
  of an inductive type is guarded by `distinctS` only (certain), a goal that becomes a `∀` (`Wp …`,
  the continuations `∀ m', …`) skips the rules whose term is a constant applied to all its explicit
  arguments with an inductive conclusion (`Mode.pi`);
* `csp_assumption` compares the hypotheses with the unfolded goal (`deepNorm`), skips the loads
  from other memories or blocks (`loadsClash`), and bounds each unification
  (`csp.assumption.maxHeartbeats`, see `csp_assumption`).
-/

namespace Guard
open Lean Meta Elab Tactic

/-- Is `n` the name of a constructor of an inductive type whose values are data (a type in
`Type _`), not proofs?  Two different such constructors never agree. -/
def isDataCtor (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some (.ctorInfo c) := env.find? n | return false
  let some (.inductInfo i) := env.find? c.induct | return false
  forallTelescopeReducing i.type fun _ s => do
    match s with
    | .sort l => return l.isNeverZero
    | _ => return false

/-- Is `n` the name of an inductive type? -/
def isInductiveType (n : Name) : MetaM Bool := do
  return match (← getEnv).find? n with
    | some (.inductInfo _) => true
    | _ => false

/-- A natural number literal: raw, or `@OfNat.ofNat _ n (instOfNatNat n)` (the type is then `Nat` up
to abbreviations such as `Ident`; not `Expr.nat?`, which accepts any instance, e.g. of `Fin 2`, where
`0` and `2` agree). -/
def natLit? (e : Lean.Expr) : Option Nat :=
  match e.rawNatLit? with
  | some n => some n
  | none =>
    if e.isAppOfArity ``OfNat.ofNat 3 && e.appArg!.isAppOf ``instOfNatNat then
      e.appFn!.appArg!.rawNatLit?
    else none

/-- A non-negative integer literal `@OfNat.ofNat Int n (instOfNat n)` (`n` raw). -/
def intNatLit? (e : Lean.Expr) : Option Int :=
  if e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appFn!.appArg!.isConstOf ``Int &&
      e.appArg!.isAppOfArity ``instOfNat 1 then
    (e.appFn!.appArg!.rawNatLit?).map Int.ofNat
  else none

/-- An integer literal: `intNatLit?`, or its negation by `Int.instNegInt`. -/
def intLit? (e : Lean.Expr) : Option Int :=
  if e.isAppOfArity ``Neg.neg 3 && e.appFn!.appFn!.appArg!.isConstOf ``Int &&
      e.appFn!.appArg!.isConstOf ``Int.instNegInt then
    (intNatLit? e.appArg!).map (- ·)
  else intNatLit? e

/-- `Wrd.repr w z` with `w` a natural number literal and `z` an integer literal: the value
`z mod 2^w`, with `w`. -/
def wrdLit? (e : Lean.Expr) : Option (Nat × Int) :=
  if e.isAppOfArity ``Wrd.repr 2 then
    match natLit? e.appFn!.appArg!, intLit? e.appArg! with
    | some w, some z => some (w, z % (2 ^ w : Nat))
    | _, _ => none
  else none

/-- `e` (in weak head normal form for reducible constants) is a rigid atom: a free variable that is not
a `let`, or a projection of a rigid atom.  Nothing reduces it. -/
partial def isRigidAtom (e : Lean.Expr) : MetaM Bool := do
  match e with
  | .fvar id =>
    let some d := (← getLCtx).find? id | return false
    return !d.isLet
  | .proj _ _ b => isRigidAtom (← whnfR (← instantiateMVars b))
  | _ => return false

/-- `e` is a fully applied constructor of an inductive type of data with at least two constructors
(so not a structure: no structure eta, not unit-like). -/
def isMultiCtorApp (e : Lean.Expr) : MetaM Bool := do
  let .const n _ := e.getAppFn | return false
  let env ← getEnv
  let some (.ctorInfo c) := env.find? n | return false
  let some (.inductInfo i) := env.find? c.induct | return false
  if i.ctors.length < 2 || e.getAppNumArgs != c.numParams + c.numFields then return false
  isDataCtor n

/-- `a` and `b` are certainly not definitionally equal (see the section header).  `depth` bounds the
descent below a common head.  With `ext` (used by `csp_assumption` only; track compile-perf/wptac2),
two more certain cases: two `∀`s whose binder types are distinct (`∀ x : A, B` and `∀ y : A', B'`
are definitionally equal only if `A` and `A'` are), and a rigid atom (`isRigidAtom`: a free variable
that is not a `let`, or a projection of one) against a fully applied constructor of a data type with
several constructors (`isMultiCtorApp`): the atom does not reduce, and without structure eta no
constructor application is definitionally equal to it. -/
partial def distinct (depth : Nat) (a b : Lean.Expr) (ext : Bool := false) : MetaM Bool := do
  let a := a.consumeMData
  let b := b.consumeMData
  if let (some x, some y) := (natLit? a, natLit? b) then return x != y
  -- two words `Wrd.repr w z₁`, `Wrd.repr w z₂` of literals with `z₁ ≢ z₂ (mod 2^w)`: two different
  -- bit vectors (no reduction can make them equal)
  if let (some (w₁, x), some (w₂, y)) := (wrdLit? a, wrdLit? b) then return w₁ == w₂ && x != y
  -- reducible constants unfolded (abbreviations such as `Block`, `Ident`)
  let a ← whnfR a
  let b ← whnfR b
  if let (some x, some y) := (natLit? a, natLit? b) then return x != y
  -- a dependent arrow (`∀`) is never an application of an inductive type
  if a.isForall || b.isForall then
    let other := if a.isForall then b else a
    if other.isForall then
      if ext && depth > 0 then
        return ← distinct (depth - 1) a.bindingDomain! b.bindingDomain! ext
      return false
    let .const c _ := other.getAppFn | return false
    return (← isInductiveType c)
  if ext then
    if ← isRigidAtom a then
      if ← isMultiCtorApp b then return true
    else if ← isRigidAtom b then
      if ← isMultiCtorApp a then return true
  let .const ca _ := a.getAppFn | return false
  let .const cb _ := b.getAppFn | return false
  if (← isInductiveType ca) && (← isInductiveType cb) then
    if ca != cb then return true
  else if (← isDataCtor ca) && (← isDataCtor cb) then
    if ca != cb then return true
  else
    return false
  -- same inductive type or same data constructor: compare the arguments
  if depth == 0 then return false
  let as := a.getAppArgs
  let bs := b.getAppArgs
  if as.size != bs.size then return false
  for i in [0:as.size] do
    if ← distinct (depth - 1) (← instantiateMVars as[i]!) (← instantiateMVars bs[i]!) ext then
      return true
  return false

/-- The goal or conclusion `e`, instantiated and in weak head normal form for reducible
constants. -/
def norm (e : Lean.Expr) : MetaM Lean.Expr := do
  whnfR (← instantiateMVars e)

/-- The type `e` of a hypothesis for `csp_assumption`: `norm`, and, when its head is then a
constant that is not an inductive type (a definition such as `BytesIn`, `OutLen`,
`Libc.HasMemcpy`), that definition unfolded once and put in weak head normal form without further
unfolding (a type definitionally equal to `e`). -/
def normHyp (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← norm e
  let .const c _ := e.getAppFn | return e
  if ← isInductiveType c then return e
  match ← unfoldDefinition? e with
  | some e' => whnfCore e'
  | none => return e

/-- The key of a rigid atom (`rigidKey?`): a natural number literal, or a free variable that is not a
`let`, or a projection of a rigid atom, normalised. -/
inductive RKey where
  | lit (n : Nat)
  | atom (e : Lean.Expr)
  deriving BEq

/-- `e` (instantiated, `whnfR`) as a rigid atom: a natural number literal, a free variable that is not
a `let`, or a projection of a rigid atom (with its base normalised).  None of them reduces, so two
different keys denote terms that are not definitionally equal (at the types used below, `Mem` and
`Block`, which are not unit-like: no structure eta can identify two of them). -/
partial def rigidKey? (e : Lean.Expr) : MetaM (Option RKey) := do
  let e ← whnfR (← instantiateMVars e)
  if let some n := natLit? e then return some (.lit n)
  match e with
  | .fvar id =>
    let some d := (← getLCtx).find? id | return none
    return if d.isLet then none else some (.atom e)
  | .proj s i b =>
    match ← rigidKey? b with
    | some (.atom b') => return some (.atom (.proj s i b'))
    | _ => return none
  | _ => return none

/-- The memory and the block of a load (`Mem.load c m b o`, or `Mem.loadv c m a` with `a` a `Vptr b o`
after `whnfR`), as rigid keys when they are rigid atoms, and whether the load reads a pointer
(`Mem.load`, or `Mem.loadv` of a `Vptr`). -/
structure LoadKeys where
  mem : Option RKey
  blk : Option RKey
  ptr : Bool

/-- `LoadKeys` of the left-hand side of the equation `e` (normalised), if it is a load. -/
def loadKeys? (e : Lean.Expr) : MetaM (Option LoadKeys) := do
  let some (_, l, _) := e.eq? | return none
  let l ← norm l
  if l.isAppOfArity ``CompCert.Mem.load 4 then
    return some { mem := ← rigidKey? (l.getArg! 1), blk := ← rigidKey? (l.getArg! 2), ptr := true }
  if l.isAppOfArity ``CompCert.Mem.loadv 3 then
    let a ← norm (l.getArg! 2)
    if a.isAppOfArity ``CompCert.Val.Vptr 2 then
      return some { mem := ← rigidKey? (l.getArg! 1), blk := ← rigidKey? (a.getArg! 0), ptr := true }
    return some { mem := ← rigidKey? (l.getArg! 1), blk := none, ptr := false }
  return none

/-- Two loads that cannot be unified: one of them reads a pointer (so both must reduce to the
`Mem.load` of a block, whose test `Mem.validAccess` starts with `Mem.rangePerm m b …`), and their
memories, or their blocks, are different rigid atoms.  `Mem.rangePerm` is defined by well-founded
recursion, hence irreducible: the two loads reduce to terms stuck on `Mem.rangePerm m₁ b₁ …` and
`Mem.rangePerm m₂ b₂ …` (or one of them to `none`), which unify only if the memories and the blocks
do. -/
def loadsClash (a b : LoadKeys) : Bool :=
  (a.ptr || b.ptr) &&
  (match a.mem, b.mem with
    | some x, some y => x != y
    | _, _ => false) ||
  (a.ptr && b.ptr &&
    match a.blk, b.blk with
    | some x, some y => x != y
    | _, _ => false)

/-- `e` with the definitions at its head unfolded (at most `fuel` times), each time put in weak head
normal form for reducible constants, until its head is a `∀`, an inductive type or a constant that
does not unfold: a term definitionally equal to `e` (`Wp …` becomes a `∀`, `LocalAccessOK …` an
equation, `a < b` on `Nat` an application of the inductive `Nat.le`). -/
partial def deepNorm (e : Lean.Expr) (fuel : Nat := 8) : MetaM Lean.Expr := do
  let e ← norm e
  if fuel == 0 || e.isForall then return e
  let .const c _ := e.getAppFn | return e
  if ← isInductiveType c then return e
  match ← unfoldDefinition? e with
  | some e' => deepNorm (← whnfCore e') (fuel - 1)
  | none => return e

/-- The goal is an application of an inductive type (the only goals the guards act on). -/
def guardable (goal : Lean.Expr) : MetaM Bool := do
  let .const c _ := goal.getAppFn | return false
  isInductiveType c

/-! ### Skeletons: `distinct` and `clash` on precomputed data

`distinct depth a b` normalises the subterms of `a` and `b` it compares (`whnfR`, literal tests) and
compares their heads.  A `Skel` holds, for one term and down to a given depth, exactly the facts
`distinct` reads of it (the literal tests before and after `whnfR`, whether the head is a `∀`, an
inductive type, a data constructor or another constant, and the arguments below an inductive or
constructor head), so that `distinctS depth (skel depth a) (skel depth b) = distinct depth a b` (since
track compile-perf/wptac2, `skel` also replaces a constant defined as a constructor application by its
value, so `distinctS` may decide more: still certain, the value is definitionally equal).
The skeleton of the conclusion of a rule depends only on the constant (cached for the process,
`constSummCache`), that of the goal is computed once per call; comparing skeletons involves no
unification and no normalisation. -/

/-- The facts `distinct` reads of a term (see the section header).  `kind`: 0 head not a constant,
1 a `∀`, 2 an inductive type, 3 a data constructor, 4 another constant. -/
inductive Skel where
  | mk (pre : Option Nat) (preW : Option (Nat × Int)) (post : Option Nat) (kind : UInt8)
      (head : Name) (args : Array Skel)

/-- `e` itself, or, when it is a constant (without arguments) defined as a constructor application
(`typeBool := Tint IBool Unsigned noattr`), that value: a definitionally equal term (one delta step)
whose head is a constructor, obtained without any computation (track compile-perf/wptac2). -/
def unfoldCtorConst (e : Lean.Expr) : MetaM Lean.Expr := do
  let .const n us := e | return e
  let some (.defnInfo d) := (← getEnv).find? n | return e
  let .const c _ := d.value.getAppFn | return e
  unless (← getEnv).isConstructor c do return e
  return d.value.instantiateLevelParams d.levelParams us

/-- The skeleton of `e` to depth `depth` (the normalisation steps of `distinct`, in its order; a
constant defined as a constructor application is replaced by that value, `unfoldCtorConst`). -/
partial def skel (depth : Nat) (e : Lean.Expr) : MetaM Skel := do
  let e := e.consumeMData
  let pre := natLit? e
  let preW := wrdLit? e
  let e ← whnfR (← unfoldCtorConst e)
  let post := natLit? e
  if e.isForall then return .mk pre preW post 1 .anonymous #[]
  let .const c _ := e.getAppFn | return .mk pre preW post 0 .anonymous #[]
  let kind : UInt8 ← if ← isInductiveType c then pure 2 else if ← isDataCtor c then pure 3 else pure 4
  if kind == 4 || depth == 0 then return .mk pre preW post kind c #[]
  let args ← e.getAppArgs.mapM fun a => do skel (depth - 1) (← instantiateMVars a)
  return .mk pre preW post kind c args

/-- `distinct` on skeletons (of depth at least `depth`): the same case analysis, in the same order. -/
partial def distinctS (depth : Nat) : Skel → Skel → Bool
  | .mk pa wa qa ka ha as, .mk pb wb qb kb hb bs =>
    match pa, pb with
    | some x, some y => x != y
    | _, _ =>
    match wa, wb with
    | some (w₁, x), some (w₂, y) => w₁ == w₂ && x != y
    | _, _ =>
    match qa, qb with
    | some x, some y => x != y
    | _, _ =>
    if ka == 1 || kb == 1 then
      if ka == 1 && kb == 1 then false else (if ka == 1 then kb else ka) == 2
    else if (ka == 2 && kb == 2) || (ka == 3 && kb == 3) then
      if ha != hb then true
      else if depth == 0 then false
      else if as.size != bs.size then false
      else (as.zip bs).any fun (x, y) => distinctS (depth - 1) x y
    else false

/-- What `clash` reads of a normalised goal or conclusion: its skeleton to depth 3, whether it is a
`∀`, and for an equation the head of its left-hand side (after `norm`; `none`: not a constant) with
the skeletons of its arguments to depth 2. -/
structure Summ where
  top : Skel
  isForall : Bool
  eq : Option (Option (Name × Array Skel))

/-- The summary of `e`, which is already normalised (`norm`, or `whnfR` of a conclusion). -/
def summ (e : Lean.Expr) : MetaM Summ := do
  let top ← skel 3 e
  let eq ← match e.eq? with
    | some (_, l, _) => do
      let l ← norm l
      match l.getAppFn with
      | .const c _ => pure (some (some (c, ← l.getAppArgs.mapM fun a => do skel 2 (← instantiateMVars a))))
      | _ => pure (some none)
    | none => pure none
  return { top, isForall := e.isForall, eq }

/-- The head-symbol guard on summaries: the conclusion cannot close the goal.  `distinct` at depth
3, or both are equations whose left-hand sides have different head constants, or the same head
constant applied to arguments of which one pair is `distinct` at depth 2. -/
def clashS (g c : Summ) : Bool :=
  distinctS 3 g.top c.top ||
  match g.eq, c.eq with
  | some (some (c₁, as)), some (some (c₂, bs)) =>
    c₁ != c₂ || (as.size == bs.size && (as.zip bs).any fun (x, y) => distinctS 2 x y)
  | _, _ => false

/-- What the guards read of a global constant used as a rule: the summary of its conclusion below
all its binders (`forallTelescope`, then `whnfR`), its number of explicit binders, whether it
has no binder or its last binder is explicit, and `final`: the inductive type at the head of the
body of its type below all its binders, unfolded (`finalInd?`), if that body is an application of an
inductive type. -/
structure ConstSumm where
  concl : Summ
  nExplicit : Nat
  lastExplicit : Bool
  final : Option Name := none

initialize constSummCache : IO.Ref (Std.HashMap Name (Option ConstSumm)) ← IO.mkRef {}

/-- The inductive type at the head of the body of the type `ty` below all its binders, those exposed
by unfolding head definitions included (`deepNorm` at each level, at most `fuel` binders), if that
body is an application of an inductive type.  Each step gives a definitionally equal term. -/
partial def finalInd? (ty : Lean.Expr) (fuel : Nat := 64) : MetaM (Option Name) := do
  let e ← deepNorm ty
  if e.isForall then
    if fuel == 0 then return none
    return ← withLocalDecl e.bindingName! e.bindingInfo! e.bindingDomain! fun x =>
      finalInd? (e.bindingBody!.instantiate1 x) (fuel - 1)
  let .const c _ := e.getAppFn | return none
  return if ← isInductiveType c then some c else none

/-- `ConstSumm` of the constant `n` (`none`: not in the environment), cached for the process (it
depends only on the type of `n` and on the reducible constants). -/
def constSumm (n : Name) : MetaM (Option ConstSumm) := do
  if let some r := (← constSummCache.get)[n]? then return r
  let r ← match (← getEnv).find? n with
    | none => pure none
    | some ci => forallTelescope ci.type fun xs body => do
      let body ← whnfR body
      let concl ← summ body
      let bis ← xs.mapM fun x => x.fvarId!.getBinderInfo
      let nExplicit := (bis.filter (· == .default)).size
      let lastExplicit := match bis.back? with
        | none => true
        | some bi => bi == .default
      let final ← finalInd? ci.type
      pure (some { concl, nExplicit, lastExplicit, final })
  constSummCache.modify (·.insert n r)
  return r

/-! ### Candidates -/

/-- The part of a candidate tactic the guard reads (as `Guard.fails` did): `exact t` / `apply t`
with the head identifier of `t` (below applications, parentheses and `@`), the number of positional
arguments and whether `t` is a plain application of the identifier (no `@`, no parentheses around
the function, no named argument, no `..`), possibly under parentheses or at the head of a sequence;
or a `first` (every alternative must fail); or anything else. -/
inductive Shape where
  | head (id : Syntax) (nargs : Nat) (plain : Bool) (isApply : Bool)
  | first (alts : Array Shape)
  | other
  deriving Inhabited

/-- The shape of the term of `exact`/`apply`. -/
partial def termShape (t : Syntax) (k : Nat) (plain : Bool) (isApply : Bool) : Shape :=
  let kd := t.getKind
  if kd == ``Lean.Parser.Term.app then
    let args := t[1].getArgs
    let npos := (args.filter fun a =>
      !a.isOfKind ``Lean.Parser.Term.namedArgument && !a.isOfKind ``Lean.Parser.Term.ellipsis).size
    termShape t[0] (k + npos) (plain && k == 0 && npos == args.size) isApply
  else if kd == ``Lean.Parser.Term.paren then termShape t[1] k false isApply
  else if kd == ``Lean.Parser.Term.explicit then termShape t[1] k false isApply
  else if t.isIdent then .head t k plain isApply
  else .other

/-- The shape of a candidate tactic. -/
partial def shapeOf (tac : Syntax) : Shape :=
  let k := tac.getKind
  if k == ``Lean.Parser.Tactic.exact || k == ``Lean.Parser.Tactic.apply then
    termShape tac[1] 0 true (k == ``Lean.Parser.Tactic.apply)
  else if k == ``Lean.Parser.Tactic.paren then shapeOf tac[1]
  -- `t <;> u` runs `t` first: it fails if `t` does
  else if k == `Lean.Parser.Tactic.«tactic_<;>_» then shapeOf tac[0]
  else if k == ``Lean.Parser.Tactic.tacticSeq then shapeOf tac[0]
  else if k == ``Lean.Parser.Tactic.tacticSeq1Indented || k == ``Lean.Parser.Tactic.tacticSeqBracketed then
    let args := (if k == ``Lean.Parser.Tactic.tacticSeqBracketed then tac[1] else tac[0]).getSepArgs
    match args[0]? with
    | some t => shapeOf t
    | none => .other
  else if k == ``Lean.Parser.Tactic.first then .first (tac[1].getArgs.map fun alt => shapeOf alt[1])
  else .other

/-- The alternatives of a `first` (possibly the only tactic of a sequence), if `stx` is one. -/
def firstAlts? (stx : Syntax) : Option (Array Syntax) :=
  let stx :=
    if stx.getKind == ``Lean.Parser.Tactic.tacticSeq then
      let s := stx[0]
      if s.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented || s.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then
        let args := (if s.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then s[1] else s[0]).getSepArgs
        if args.size == 1 then args[0]! else stx
      else stx
    else stx
  if stx.getKind == ``Lean.Parser.Tactic.first then some (stx[1].getArgs.map (·[1])) else none

/-- A tactic sequence of exactly one tactic (no separator), as that tactic (recursively): running
it runs that tactic.  So that an alternative `| csp_assumption` of `csp_first` (a sequence) and the
rule `csp_assumption` of `csp_fact` are recognised as the same candidate (track compile-perf/wptac2:
before, `csp_eval` ran `csp_assumption` twice on every goal it did not close by it). -/
partial def unwrapSeq (stx : Syntax) : Syntax :=
  if stx.getKind == ``Lean.Parser.Tactic.tacticSeq then
    let s := stx[0]
    let seq? :=
      if s.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented then some s[0]
      else if s.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then some s[1]
      else none
    match seq? with
    | some seq => if seq.getNumArgs == 1 then unwrapSeq seq[0] else stx
    | none => stx
  else stx

/-- `first | t₁ | … | tₙ` as the sequence of its alternatives (recursively), each with `last`: it is
the last alternative of every enclosing `first` (it then keeps the error recovery mode of the whole
tactic; the others run without error recovery, as `first` runs them).  A sequence of one tactic is
replaced by that tactic (`unwrapSeq`). -/
partial def flatten (stx : Syntax) (last : Bool) (acc : Array (Syntax × Bool)) : Array (Syntax × Bool) :=
  match firstAlts? stx with
  | some alts => Id.run do
    let mut acc := acc
    for h : i in [0:alts.size] do
      acc := flatten alts[i] (last && i + 1 == alts.size) acc
    return acc
  | none => acc.push (unwrapSeq stx, last)

/-- A hash of a syntax tree compatible with `Syntax.structEq` (source positions ignored). -/
partial def synHash : Syntax → UInt64
  | .missing => 7
  | .node _ k args => args.foldl (fun h a => mixHash h (synHash a)) (hash k)
  | .atom _ v => mixHash 11 (hash v)
  | .ident _ _ v _ => mixHash 13 (hash v)

/-- The summary of the type of `c a₁ … aₖ` (the constants applied with `mkAppM`, which fills the
implicit arguments by unification, as the elaborator does), cached for the process: `none` when
`mkAppM` fails or the type is a `∀`. -/
initialize instSummCache : IO.Ref (Std.HashMap (List Name) (Option Summ)) ← IO.mkRef {}

def instSumm (c : Name) (args : List Name) : MetaM (Option Summ) := do
  let key := c :: args
  if let some r := (← instSummCache.get)[key]? then return r
  let r ← try
      let e ← mkAppM c (← args.toArray.mapM fun a => mkConstWithFreshMVarLevels a)
      let ty ← whnfR (← instantiateMVars (← inferType e))
      if ty.isForall then pure none else pure (some (← summ ty))
    catch _ => pure none
  instSummCache.modify (·.insert key r)
  return r

/-- The pre-resolved global constants of an identifier (the identifiers of syntax quotations carry
them), as `preprocessSyntaxAndResolve` reads them. -/
def preNames (id : Syntax) : List Name :=
  match id with
  | .ident _ _ _ pre => pre.filterMap fun | .decl n [] => some n | _ => none
  | _ => []

/-- The resolution of an identifier as `resolveGlobalConstNoOverload` (`none`: it fails); with
pre-resolved names it depends only on them and is cached for the process. -/
initialize resolveCache : IO.Ref (Std.HashMap (List Name) (Option Name)) ← IO.mkRef {}

def resolveId (id : Syntax) : TacticM (Option Name) := do
  let pre := preNames id
  if pre.isEmpty then
    try return some (← resolveGlobalConstNoOverload id) catch _ => return none
  if let some r := (← resolveCache.get)[pre]? then return r
  let r ← try pure (some (← resolveGlobalConstNoOverload id)) catch _ => pure none
  resolveCache.modify (·.insert pre r)
  return r

/-- The head of an `exact`/`apply` candidate as the guard uses it: the user name of the head
identifier (macro scopes erased; the guard does not act when a hypothesis of the local context has
this name, as `Guard.termHead?` did); the identifier itself when it has no pre-resolved name (it is
then resolved at each call, in the scope of the call); otherwise the summary of its constant and,
when the positional arguments are all identifiers of pre-resolved constants, the summary of the type
of the application (`instSumm`); the number of positional arguments; whether the term is a plain
application. -/
structure HeadInfo where
  uname : Name
  dyn : Option Syntax
  summ : Option ConstSumm
  inst : Option Summ
  nargs : Nat
  plain : Bool
  /-- the tactic is `apply` (not `exact`) -/
  isApply : Bool := false

/-- `Shape` with its heads resolved (`HeadInfo`). -/
inductive RShape where
  | head (h : HeadInfo)
  | first (alts : Array RShape)
  | other
  deriving Inhabited

/-- The positional arguments of a plain application `f a₁ … aₖ` (the term of `exact`/`apply`). -/
def plainArgs (t : Syntax) : Array Syntax :=
  if t.getKind == ``Lean.Parser.Term.app then t[1].getArgs else #[]

/-- Resolve the heads of a shape. -/
partial def resolveShape (tac : Syntax) : Shape → TacticM RShape
  | .other => return .other
  | .first alts => do
    -- the alternatives of the `first` of `tac`
    let stxs := (firstAlts? tac).getD #[]
    let mut out := #[]
    for h : i in [0:alts.size] do
      out := out.push (← resolveShape (stxs[i]?.getD .missing) alts[i])
    return .first out
  | .head id k plain isApply => do
    let uname := id.getId.eraseMacroScopes
    if (preNames id).isEmpty then
      return .head { uname, dyn := some id, summ := none, inst := none, nargs := k, plain, isApply }
    let some n ← resolveId id | return .other
    let summ ← constSumm n
    let mut inst := none
    if plain && k > 0 then
      -- the term of `exact`/`apply`: `tac[1]` below a possible sequence or parentheses
      let args := plainArgs (termOf? tac |>.getD .missing)
      if args.size == k && args.all (fun a => a.isIdent && !(preNames a).isEmpty) then
        let mut names := #[]
        let mut ok := true
        for a in args do
          match ← resolveId a with
          | some an => names := names.push an
          | none => ok := false
        if ok then inst ← instSumm n names.toList
    return .head { uname, dyn := none, summ, inst, nargs := k, plain, isApply }
where
  /-- The term of the `exact`/`apply` at the head of `tac` (as `shapeOf` descends). -/
  termOf? (tac : Syntax) : Option Syntax :=
    let k := tac.getKind
    if k == ``Lean.Parser.Tactic.exact || k == ``Lean.Parser.Tactic.apply then some tac[1]
    else if k == ``Lean.Parser.Tactic.paren then termOf? tac[1]
    else if k == `Lean.Parser.Tactic.«tactic_<;>_» then termOf? tac[0]
    else if k == ``Lean.Parser.Tactic.tacticSeq then termOf? tac[0]
    else if k == ``Lean.Parser.Tactic.tacticSeq1Indented || k == ``Lean.Parser.Tactic.tacticSeqBracketed then
      let args := (if k == ``Lean.Parser.Tactic.tacticSeqBracketed then tac[1] else tac[0]).getSepArgs
      match args[0]? with
      | some t => termOf? t
      | none => none
    else none

/-- A candidate of `csp_first`: the tactic, whether it keeps the run mode of its alternative
(`last`, see `flatten`), its hash and its resolved shape. -/
structure Cand where
  stx : Syntax
  last : Bool
  hash : UInt64
  shape : RShape

def mkCand (stx : Syntax) (last : Bool) : TacticM Cand := do
  return { stx, last, hash := synHash stx, shape := ← resolveShape stx (shapeOf stx) }

/-- The rules of `csp_fact` in scope: the expansions of its `macro_rules` (`first` flattened,
duplicates dropped: the first occurrence is kept), and their hashes. -/
structure FactBlock where
  cands : Array Cand
  hashes : Std.HashMap UInt64 (Array Syntax)

/-- The `FactBlock`s, cached for the process by the list of the rules in scope (their declaration
names). -/
initialize factCache : IO.Ref (Std.HashMap (List Name) FactBlock) ← IO.mkRef {}

/-- How the guard treats the goal of a `csp_first` call:
* `orig g`: the goal (after `norm`) is an application of an inductive type: the head-symbol guard
  `clashS` (as before track `cperf-wptac`);
* `deep g`: it becomes one after `deepNorm` (its head definitions unfolded): `distinctS` only
  (certain);
* `pi`: after `deepNorm` it is a `∀` whose first binder is explicit (no implicit lambda is inserted
  when it is the expected type): an `exact`/`apply` whose term is a plain application of a constant
  with exactly as many explicit binders as positional arguments, no binder after the last explicit
  one and a conclusion that is an application of an inductive type (after `whnfR`), or whose
  application to its arguments (`instSumm`) has such a type, cannot close it: the type of the term
  is that application (no binder is left for `apply` to keep), and no reduction turns it into a
  `∀`.  Moreover (track compile-perf/wptac2), `final`: the inductive type `J` at the head of the
  body of the goal below all its binders, unfolded (`Guard.finalInd?`), if any; an `apply c …`
  whose constant `c` has a final inductive type `I ≠ J` (`ConstSumm.final`) cannot close it: `apply`
  compares the goal with the types `R_i` of its term applied to `i` new metavariables, each a chain of
  `∀`s ending in an application of `I` (no assignment of the metavariables changes that head), while
  the goal is a chain of `∀`s ending in an application of `J`; two such chains are definitionally
  equal only binder by binder, so the two bodies would face each other (or a `∀` would face a body
  that is not one).  (`exact` is not covered: its elaboration may insert a coercion.) -/
inductive Mode where
  | orig (g : Summ)
  | deep (g : Summ)
  | pi (final : Option Name := none)

/-- The shape certainly fails on the goal (`Guard.fails` on summaries).  The conclusion used is the
type of the application when known (`HeadInfo.inst`: the type the elaborated term has), otherwise
the conclusion of the constant below its binders. -/
partial def failsS (lnames : NameSet) (mode : Mode) : RShape → TacticM Bool
  | .other => return false
  | .first alts => alts.allM (failsS lnames mode)
  | .head h => do
    if lnames.contains h.uname then return false
    let (cs?, inst) ← match h.dyn with
      | some id => do
        let some n ← resolveId id | return false
        pure (← constSumm n, none)
      | none => pure (h.summ, h.inst)
    let some cs := cs? | return false
    match mode with
    | .orig g =>
      match inst with
      | some s => return clashS g s
      | none => return !cs.concl.isForall && clashS g cs.concl
    | .deep g =>
      match inst with
      | some s => return distinctS 3 g.top s.top
      | none => return !cs.concl.isForall && distinctS 3 g.top cs.concl.top
    | .pi final =>
      if h.isApply then
        if let (some i, some j) := (cs.final, final) then
          if i != j then return true
      let ind (s : Summ) : Bool := match s.top with
        | .mk _ _ _ kind _ _ => !s.isForall && kind == 2
      match inst with
      | some s => if h.plain && ind s then return true
      | none => pure ()
      return h.plain && h.nargs == cs.nExplicit && cs.lastExplicit && ind cs.concl

end Guard

initialize Lean.registerTraceClass `csp.assumption

register_option csp.assumption.maxHeartbeats : Nat := {
  defValue := 10000
  descr := "csp_assumption: heartbeat budget (in thousands, as maxHeartbeats) of the unification \
    of the goal with one hypothesis; a hypothesis whose unification exceeds it is treated as not \
    matching (0: no budget)"
}

/-- `isDefEq a b` within `budget` heartbeats (raw count; `0`: unbounded): `none` when the budget is
exhausted (the state is then restored).  When the heartbeats left to the declaration
(`maxHeartbeats`) are fewer than `budget`, the plain `isDefEq` runs (its own limit applies as
before). -/
def Guard.isDefEqWithin (a b : Lean.Expr) (budget : Nat) : Lean.Meta.MetaM (Option Bool) := do
  if budget == 0 then return some (← Lean.Meta.isDefEq a b)
  let ctx ← readThe Lean.Core.Context
  let now ← IO.getNumHeartbeats
  if ctx.maxHeartbeats != 0 && ctx.maxHeartbeats - (now - ctx.initHeartbeats) ≤ budget then
    return some (← Lean.Meta.isDefEq a b)
  let s ← Lean.saveState
  Lean.tryCatchRuntimeEx
    (withTheReader Lean.Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := budget })
      (some <$> Lean.Meta.isDefEq a b))
    (fun ex => do
      if ex.isMaxHeartbeat then
        s.restore
        return none
      throw ex)

/-- `assumption` on a goal that is a proposition only: never closes a data goal (a `Val`, `Block`,
`Ptrofs` metavariable left by an evaluation rule) with an unrelated local of that type (review
`csd-wp4-review2`).  The hypotheses whose type is `Guard.distinct` (with its certain extensions,
`ext`) from the goal (both with their head definitions unfolded, `Guard.deepNorm`) are skipped
without unification, and so are the loads from another memory or block (`Guard.loadsClash`): the same
hypothesis is found as by `assumption`, the last one whose type is definitionally equal to the goal.

Each remaining unification runs within `csp.assumption.maxHeartbeats` (thousands of heartbeats,
default 10000); a hypothesis whose unification exceeds it is treated as not matching (track
`cperf-wptac`: in the build, every unification that exceeded it failed, after up to 20 s; the
successful ones stay below 400 heartbeat-thousands).  When no hypothesis matches, the error names the
hypotheses whose unification ran out of budget; when one matches, those later in the context that ran
out are reported under `trace.csp.assumption`.  `set_option csp.assumption.maxHeartbeats 0` removes the
bound. -/
elab "csp_assumption" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let t ← g.getType
    unless ← Lean.Meta.isProp t do
      throwError "csp_assumption: the goal is not a proposition"
    g.checkNotAssigned `csp_assumption
    let t ← Lean.instantiateMVars t
    let tn ← Guard.deepNorm t
    let tl ← Guard.loadKeys? tn
    let budget := csp.assumption.maxHeartbeats.get (← Lean.getOptions) * 1000
    let decls := (← Lean.getLCtx).foldl (init := #[]) fun acc d => acc.push d
    let mut found : Option Lean.FVarId := none
    let mut exhausted : Array Lean.Name := #[]
    -- the inductive type at the head of the unfolded goal, if any
    let tInd? : Option Lean.Name ← match tn.getAppFn with
      | .const c _ => do
        let ind ← Guard.isInductiveType c
        pure (if ind then some c else none)
      | _ => pure none
    for d in decls.reverse do
      if d.isImplementationDetail then continue
      -- a hypothesis whose type is an application of an inductive type, against a `∀` goal or a goal
      -- headed by another inductive type: skipped at once (the decision of `distinct` below)
      if let .const c _ := d.type.consumeMData.getAppFn then
        if (tn.isForall || (tInd?.isSome && tInd? != some c)) && (← Guard.isInductiveType c) then
          continue
      let hn ← Guard.deepNorm d.type
      if ← Guard.distinct 3 tn hn (ext := true) then continue
      if let some kt := tl then
        if let some kh ← Guard.loadKeys? hn then
          if Guard.loadsClash kt kh then continue
      match ← Guard.isDefEqWithin t d.type budget with
      | some true => found := some d.fvarId; break
      | some false => pure ()
      | none => exhausted := exhausted.push d.userName
    match found with
    | some h =>
      unless exhausted.isEmpty do
        trace[csp.assumption] "the unification with {exhausted.toList} exceeded \
          `csp.assumption.maxHeartbeats` ({budget / 1000} thousand heartbeats); an earlier hypothesis was used"
      g.assign (Lean.mkFVar h); Lean.Elab.Tactic.replaceMainGoal []
    | none =>
      if exhausted.isEmpty then
        throwError "csp_assumption: no hypothesis matches the goal"
      throwError "csp_assumption: no hypothesis matches the goal; the unification with {exhausted.toList} \
        exceeded the budget `csp.assumption.maxHeartbeats` ({budget / 1000} thousand heartbeats; \
        `set_option csp.assumption.maxHeartbeats 0` removes it)"

/-- Program facts used by `csp_eval` (global symbols, function pointers, composites): a program
extends it with `macro_rules | `(tactic| csp_fact) => `(tactic| exact …)`. -/
syntax "csp_fact" : tactic
macro_rules | `(tactic| csp_fact) => `(tactic| csp_assumption)

/-- `first | tac₁ | … | tacₙ` with the guards: an alternative that is `Guard.fails` on the goal is
skipped (when the goal is `Guard.guardable`), and an alternative `csp_fact` stands for the list of
its rules (the expansions of the `macro_rules` of `csp_fact` in scope, in the order in which
`csp_fact` itself tries them), each guarded in the same way; a candidate equal to an earlier one
(`Syntax.structEq`) is dropped, since it is reached only after the earlier one failed on the same
state.  Otherwise as `first`: the
alternatives run in order, each but the last without error recovery, and the first success
wins. -/
syntax (name := cspFirst) "csp_first " withPosition((ppDedent(ppLine) colGe "| " tacticSeq)+) : tactic

/-- The candidates of a `csp_first` whose alternatives are a fixed syntax object built once per
process (`static`: `csp_eval_step`), by the name of that syntax and the rules of `csp_fact` in
scope (the key of `factCache`): the list `uniq` of `evalCspFirstCore` depends only on them. -/
initialize Guard.staticCandCache :
    IO.Ref (Std.HashMap (Lean.Name × List Lean.Name) (Array (Lean.Syntax × Bool × Guard.RShape))) ← IO.mkRef {}

open Lean Elab Tactic in
/-- `csp_first` on the alternatives of `stx`; `static`: `stx` is a syntax object built once per
process under that name, so that its candidates are cached (`Guard.staticCandCache`). -/
partial def evalCspFirstCore (stx : Syntax) (static : Option Name := none) : TacticM Unit := do
  let alts := stx[1].getArgs.map (·[1])
  if alts.isEmpty then throwUnsupportedSyntax
  let g ← getMainGoal
  let factStx ← `(tactic| csp_fact)
  let uniq ← match static with
    | none => candidates alts g factStx
    | some n => do
      let key := (n, (macroAttribute.getEntries (← getEnv) factStx.raw.getKind).map (·.declName))
      match (← Guard.staticCandCache.get)[key]? with
      | some u => pure u
      | none => do
        let u ← candidates alts g factStx
        Guard.staticCandCache.modify (·.insert key u)
        pure u
  -- the guard
  let mode? : Option Guard.Mode ← g.withContext do
    let goal ← Guard.norm (← g.getType)
    if ← Guard.guardable goal then return some (.orig (← Guard.summ goal))
    let goal' ← Guard.deepNorm goal
    if goal'.isForall then
      if goal'.bindingInfo! != .default then return none
      let fin ← Lean.tryCatchRuntimeEx (Guard.finalInd? goal') fun _ => pure none
      return some (.pi fin)
    if ← Guard.guardable goal' then return some (.deep (← Guard.summ goal'))
    return none
  let mut run : Array (Syntax × Bool) := #[]
  match mode? with
  | none => run := uniq.map fun (t, nr, _) => (t, nr)
  | some mode =>
    let lnames ← g.withContext do
      return (← getLCtx).foldl (fun s d => s.insert d.userName) ({} : NameSet)
    for (t, nr, sh) in uniq do
      let skip ← g.withContext <| (try Guard.failsS lnames mode sh catch _ => pure false)
      unless skip do run := run.push (t, nr)
  if run.isEmpty then throwError "csp_first: no alternative applies"
  loop run 0
where
  loop (cands : Array (Syntax × Bool)) (i : Nat) : TacticM Unit := do
    let (t, nr) := cands[i]!
    if i + 1 == cands.size then
      if nr then withoutRecover (evalTactic t) else evalTactic t
    else if nr then evalTactic t <|> loop cands (i + 1)
    else try evalTactic t catch _ => loop cands (i + 1)
  /-- The candidates of the alternatives `alts`, with `true` when they run without error recovery
  (as the alternatives of `first` but the last; the last rule of a last `csp_fact` runs as
  `csp_fact` itself would), duplicates dropped, each with its resolved shape. -/
  candidates (alts : Array Syntax) (g : MVarId) (factStx : TSyntax `tactic) :
      TacticM (Array (Syntax × Bool × Guard.RShape)) := do
    let mut uniq : Array (Syntax × Bool × Guard.RShape) := #[]
    -- the candidates seen so far, for the removal of duplicates: those of the alternatives (by hash)
    -- and the blocks of rules of `csp_fact` (each with its own table)
    let mut seen : Std.HashMap UInt64 (Array Syntax) := {}
    let mut blocks : Array Guard.FactBlock := #[]
    for h : j in [0:alts.size] do
      let alt := alts[j]
      let nr := j + 1 < alts.size
      let isFact := alt.getKind == ``Lean.Parser.Tactic.tacticSeq &&
        alt[0].getKind == ``Lean.Parser.Tactic.tacticSeq1Indented &&
        alt[0][0].getSepArgs.size == 1 && alt[0][0].getSepArgs[0]!.getKind == factStx.raw.getKind
      if isFact then
        let entries := macroAttribute.getEntries (← getEnv) factStx.raw.getKind
        let key := entries.map (·.declName)
        let fb ← match (← Guard.factCache.get)[key]? with
          | some fb => pure fb
          | none => do
            let mut fl : Array (Syntax × Bool) := #[]
            for m in entries do
              let stx'? ← (try pure (some (← adaptMacro m.value factStx.raw)) catch _ => pure none)
              if let some stx' := stx'? then fl := Guard.flatten stx' true fl
            let mut hashes : Std.HashMap UInt64 (Array Syntax) := {}
            let mut cs := #[]
            for (t, l) in fl do
              let c ← g.withContext (Guard.mkCand t l)
              let prev := hashes.getD c.hash #[]
              unless prev.any (·.structEq c.stx) do
                cs := cs.push c
                hashes := hashes.insert c.hash (prev.push c.stx)
            let fb : Guard.FactBlock := { cands := cs, hashes }
            Guard.factCache.modify (·.insert key fb)
            pure fb
        for c in fb.cands do
          let dup := (seen.getD c.hash #[]).any (·.structEq c.stx) ||
            blocks.any fun b => (b.hashes.getD c.hash #[]).any (·.structEq c.stx)
          unless dup do uniq := uniq.push (c.stx, if c.last then nr else true, c.shape)
        blocks := blocks.push fb
      else
        for (t, l) in Guard.flatten alt true #[] do
          let c ← g.withContext (Guard.mkCand t l)
          let prev := seen.getD c.hash #[]
          let dup := prev.any (·.structEq c.stx) ||
            blocks.any fun b => (b.hashes.getD c.hash #[]).any (·.structEq c.stx)
          unless dup do
            uniq := uniq.push (c.stx, if l then nr else true, c.shape)
            seen := seen.insert c.hash (prev.push c.stx)
    return uniq

@[tactic cspFirst] def evalCspFirst : Lean.Elab.Tactic.Tactic := fun stx => evalCspFirstCore stx

/-! ## Statement steps -/

namespace StepGuard
open Lean Meta Elab Tactic

/-- The shape of a state: its constructor and, for `State f s k e m` / `ExprState f x k e m`, the
constructors of `s` / `x`, of the first explicit field of `s` / `x` (`a1`: the initialisation of a
`for`, the first statement of a sequence, the value of `Eval`, …) and of `k` (`none`: not a
constructor application in weak head normal form, or unknown). -/
structure Pat where
  st : Option Name := none
  a : Option Name := none
  a1 : Option Name := none
  k : Option Name := none

/-- `e` instantiated and in weak head normal form: for reducible constants only (`whnfR`), or for
the default transparency (`deep`, for the goal: the statement may be a definition, e.g. the body of
the function, which `apply` unfolds too). -/
def hnf (deep : Bool) (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← instantiateMVars e
  if deep then whnfD e else whnfR e

/-- The constructor at the head of `e` (instantiated, in weak head normal form), if any. -/
def ctorHead? (e : Lean.Expr) (deep : Bool := false) : MetaM (Option Name) := do
  let e ← hnf deep e
  let .const c _ := e.getAppFn | return none
  return if (← getEnv).isConstructor c then some c else none

/-- The constructor at the head of `e` and of its first explicit field, if any. -/
def ctorHead2? (e : Lean.Expr) (deep : Bool := false) : MetaM (Option Name × Option Name) := do
  let e ← hnf deep e
  let .const c _ := e.getAppFn | return (none, none)
  let some (.ctorInfo ci) := (← getEnv).find? c | return (none, none)
  if ci.numFields == 0 || e.getAppNumArgs != ci.numParams + ci.numFields then return (some c, none)
  return (some c, ← ctorHead? (e.getArg! ci.numParams) deep)

/-- The shape of the state `s`. -/
def statePat (s : Lean.Expr) (deep : Bool := false) : MetaM Pat := do
  let s ← hnf deep s
  let .const c _ := s.getAppFn | return {}
  if (c == ``CState.State || c == ``CState.ExprState) && s.getAppNumArgs == 5 then
    let (a, a1) ← ctorHead2? (s.getArg! 1) deep
    return { st := some c, a, a1, k := ← ctorHead? (s.getArg! 2) deep }
  else if (← getEnv).isConstructor c then return { st := some c }
  else return {}

/-- The source state of a step lemma (`DetStep _ _ s _ _`) or of a rule concluding `Wp _ _ _ _ s`,
below its binders. -/
def lemmaPat (n : Name) : MetaM Pat := do
  let ci ← getConstInfo n
  forallTelescope ci.type fun _ body => do
    let body ← whnfR body
    if body.isAppOfArity ``DetStep 5 then statePat (body.getArg! 2)
    else if body.isAppOfArity ``Wp 5 then statePat (body.getArg! 4)
    else return {}

initialize patCache : IO.Ref (Std.HashMap Name Pat) ← IO.mkRef {}

/-- `lemmaPat`, cached for the process. -/
def lemmaPatCached (n : Name) : MetaM Pat := do
  if let some p := (← patCache.get)[n]? then return p
  let p ← lemmaPat n
  patCache.modify (·.insert n p)
  return p

/-- Two state shapes are compatible: no position where both are known constructors that differ. -/
def compat (g p : Pat) : Bool :=
  let ok (x y : Option Name) : Bool := match x, y with
    | some a, some b => a == b
    | _, _ => true
  ok g.st p.st && ok g.a p.a && ok g.a1 p.a1 && ok g.k p.k

/-- The step lemmas deciding the alternatives of `csp_step`, in order (for `apply wp_det det_X`, the
lemma `det_X`; otherwise the applied rule). -/
def lemmas : Array Name := #[``det_seq, ``det_skip_seq, ``det_continue_seq, ``det_break_seq, ``det_do,
  ``det_val_do, ``det_if, ``wp_val_if, ``wp_val_if_cond, ``det_return_some, ``det_for_start_do,
  ``wp_val_for, ``det_skip_for3, ``det_continue_for3, ``det_break_for3, ``det_skip_for4,
  ``det_skip_while, ``det_continue_while, ``det_break_while, ``wp_val_while, ``det_skip_dowhile,
  ``det_continue_dowhile, ``det_break_dowhile, ``wp_val_dowhile, ``det_switch, ``wp_val_switch,
  ``det_skip_switch, ``det_break_switch, ``det_continue_switch, ``det_label]

/-- The alternatives of `csp_step`, in order (the alternative `i` is decided by `lemmas[i]`). -/
def alt : Nat → TacticM Syntax
  | 0 => `(tactic| apply wp_det det_seq)
  | 1 => `(tactic| apply wp_det det_skip_seq)
  | 2 => `(tactic| apply wp_det det_continue_seq)
  | 3 => `(tactic| apply wp_det det_break_seq)
  | 4 => `(tactic| apply wp_det det_do)
  | 5 => `(tactic| apply wp_det det_val_do)
  | 6 => `(tactic| apply wp_det det_if)
  | 7 => `(tactic| apply wp_val_if (boolVal_ofBool _ _ _ _))
  | 8 => `(tactic| (apply wp_val_if_cond (by rfl); dsimp only [cond]))
  | 9 => `(tactic| apply wp_det det_return_some)
  | 10 => `(tactic| apply wp_det det_for_start_do)
  | 11 => `(tactic| apply wp_val_for (boolVal_ofBool _ _ _ _))
  | 12 => `(tactic| apply wp_det det_skip_for3)
  | 13 => `(tactic| apply wp_det det_continue_for3)
  | 14 => `(tactic| apply wp_det det_break_for3)
  | 15 => `(tactic| apply wp_det det_skip_for4)
  | 16 => `(tactic| apply wp_det det_skip_while)
  | 17 => `(tactic| apply wp_det det_continue_while)
  | 18 => `(tactic| apply wp_det det_break_while)
  | 19 => `(tactic| apply wp_val_while (boolVal_ofBool _ _ _ _))
  | 20 => `(tactic| apply wp_det det_skip_dowhile)
  | 21 => `(tactic| apply wp_det det_continue_dowhile)
  | 22 => `(tactic| apply wp_det det_break_dowhile)
  | 23 => `(tactic| apply wp_val_dowhile (boolVal_ofBool _ _ _ _))
  | 24 => `(tactic| apply wp_det det_switch)
  | 25 => `(tactic| (apply wp_val_switch; rfl))
  | 26 => `(tactic| apply wp_det det_skip_switch)
  | 27 => `(tactic| apply wp_det det_break_switch)
  | 28 => `(tactic| apply wp_det det_continue_switch)
  | _ => `(tactic| apply wp_det det_label)

end StepGuard

/-- The goal `A → B` (in weak head normal form for reducible constants) with `A` an equation
`@Eq T x y` whose type `T` is an application of an inductive type other than `Option`, and `B` a
judgement `Wp _ _ _ _ _` (the branches `b = true → Wp …` left by `wp_val_if`): no alternative of
`csp_step` applies (track compile-perf/wptac2).  For each alternative, `apply` compares the goal with
the type `R_i` of its term applied to `i` new metavariables, for each `i` of its range; two `∀`s are
definitionally equal only if their binder types are and their bodies are.  The binder types met are:
the premises of the rule (a judgement `Wp …`, whose unfolding is a `∀`; a branch `b = true → Wp …`, a
`∀`; `semSwitchArg … = some z`, an equation in `Option Int`), none of them definitionally equal to
`A` (a `∀` is not an application of an inductive type; `Option Int` is not `T`); after the premises,
the unfolding of the conclusion `Wp c' Q' n' t' s'` (`c'.E n' → Inv c'.ge s' → Guard …`): there `A`
would face `c'.E n'` and the body `Inv c'.ge s' → Guard …` would face `B`, whose unfolding is
`c.E n → Inv c.ge s → Guard …`, so that `Guard …`, a `∀ j : Nat, …` (a binder in `Type`), would face
`Inv c.ge s → …` (a binder in `Prop`): never equal; further, `Inv c'.ge s'` (an `∃` or a conjunction:
the source states are constructor applications), `Nat`, `Trace`, `CState`, `j < n` (`Nat.le`),
`StarN …` and `Fin …` (a disjunction, not a `∀`) are never `A`. -/
def StepGuard.branchGoal (t : Lean.Expr) : Lean.MetaM Bool := do
  unless t.isForall do return false
  let a ← Lean.Meta.whnfR t.bindingDomain!
  unless a.isAppOfArity ``Eq 3 do return false
  let ty ← Lean.Meta.whnfR (a.getArg! 0)
  let .const tc _ := ty.getAppFn | return false
  if tc == ``Option || !(← Guard.isInductiveType tc) then return false
  if t.bindingBody!.hasLooseBVars then return false
  let b ← Lean.Meta.whnfR t.bindingBody!
  return b.isAppOfArity ``Wp 5

/-- One deterministic step of a statement, or of a value in a statement continuation: the first
alternative that succeeds of `apply wp_det det_seq`, `apply wp_det det_skip_seq`, … (the list
`StepGuard.lemmas` / `StepGuard.alt`, in that order, run as `first` runs them).  An alternative is
skipped without running when the goal is `Wp c Q n t s` and the source state of its lemma and `s`
differ in a constructor (of the state, of its statement or expression and of the first field of
that, or of its continuation, each after `whnfR`; the default transparency, `deep`, is not used:
`whnfD` of a goal's state can exhaust the recursion depth, e.g. in `Png.L2.IdatO`): the state of `Wp` is an index of the
inductive `StarN` in `Guard`, so two judgements on distinct states are never definitionally equal,
and `apply` cannot succeed.  On a branch `b = true → Wp …` (`StepGuard.branchGoal`) no alternative
runs. -/
syntax (name := cspStep) "csp_step" : tactic

open Lean Meta Elab Tactic in
@[tactic cspStep] partial def evalCspStep : Tactic := fun _ => do
  let g ← getMainGoal
  let (gp, branch) ← g.withContext do
    let t ← whnfR (← instantiateMVars (← g.getType))
    if t.isAppOfArity ``Wp 5 then return (← StepGuard.statePat (t.getArg! 4), false)
    else return ({}, ← StepGuard.branchGoal t)
  if branch then throwError "csp_step: no step rule applies (a branch `_ = _ → Wp …`)"
  let mut keep : Array Nat := #[]
  for h : i in [0:StepGuard.lemmas.size] do
    if StepGuard.compat gp (← StepGuard.lemmaPatCached StepGuard.lemmas[i]) then keep := keep.push i
  if keep.isEmpty then throwError "csp_step: no step rule applies"
  loop keep 0
where
  loop (keep : Array Nat) (i : Nat) : TacticM Unit := do
    let t ← StepGuard.alt keep[i]!
    if i + 1 == keep.size then evalTactic t
    else evalTactic t <|> loop keep (i + 1)

/-- All the deterministic steps up to an expression, a loop head (`Swhile`, `Sdowhile`,
`Sfor Sskip …`: left to `wp_loop` + `wp_det_later`), a return or a branch. -/
macro "csp_steps" : tactic => `(tactic| repeat csp_step)

/-- The `csp_first` of one step of `csp_eval`, built once per process (`csp_eval_step`). -/
initialize cspEvalStxCache : IO.Ref (Option Lean.Syntax) ← IO.mkRef none

open Lean Elab Tactic in
/-- The alternatives of one step of `csp_eval`, as a `csp_first`, built once per process: the
candidates of `evalCspFirstCore` are then computed once per set of `csp_fact` rules
(`Guard.staticCandCache`) instead of at every step (track compile-perf/wptac2: before, `csp_eval`
was a macro whose expansion `csp_first | …` was a new syntax object at every call). -/
def cspEvalStx : TacticM Syntax := do
  if let some s := (← cspEvalStxCache.get) then return s
  let s ← `(tactic| csp_first
  | csp_assumption
  | csp_fact
  | exact ev_val _ _
  | (apply ev_loc; all_goals first | csp_assumption | decide | rfl)
  | (apply lv_loc; all_goals first | csp_assumption | decide | rfl)
  | apply ev_binop
  | apply ev_unop
  | apply ev_cast
  | apply ev_addrof
  | (apply ev_load_; rfl)
  | (apply ev_ref_; rfl)
  | (apply ev_copy_; rfl)
  | apply lv_deref
  | (apply lv_global; all_goals csp_first | (apply Loc.get_none ‹_›; decide) | csp_fact)
  | (apply lv_field <;> try rfl)
  | exact evl_nil
  | apply evl_cons
  | exact boolVal_ofBool _ _ _ _
  | exact semCast_ofBool_bool _ _ _ _
  | rfl)
  cspEvalStxCache.set (some s)
  return s

/-- One step of `csp_eval`: the first of its alternatives that succeeds (`csp_first`). -/
syntax (name := cspEvalStep) "csp_eval_step" : tactic

open Lean Elab Tactic in
@[tactic cspEvalStep] def evalCspEvalStep : Tactic := fun _ => do
  evalCspFirstCore (← cspEvalStx) (static := `csp_eval)

/-- Evaluation of simple expressions (`EvalSimpleRvalue`, `EvalSimpleLvalue`,
`EvalSimpleList`) and their computed side conditions: `csp_eval_step` (the alternatives
`csp_assumption`, `csp_fact`, `exact ev_val _ _`, `ev_loc`, `lv_loc`, `ev_binop`, …, `rfl`) repeated on
every goal. -/
macro "csp_eval" : tactic => `(tactic| focus repeat' csp_eval_step)

/-- Normalisation of the values computed by `csp_eval`. -/
macro "csp_norm" : tactic => `(tactic| (
  (try dsimp only [castIntInt, Wrd.cmp, Wrd.cmpu, Expr.typeof, loadResult_int32, loadResult_ptr,
    loadResult_int64_ptr])
  (try simp only [add_repr, sub_repr, mul_repr, neg_repr, add_one_repr32, sub_one_repr32])))

/-- `exact ‹Loc _ _ _ _ _ _ _›`, skipped at once on a goal that is an application of another
inductive type (`Guard`). -/
elab "csp_loc" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let goal ← g.withContext do Guard.norm (← g.getType)
  if (← g.withContext (Guard.guardable goal)) && goal.getAppFn.constName? != some ``Loc then
    throwError "csp_loc: not a `Loc` goal"
  Lean.Elab.Tactic.evalTactic (← `(tactic| exact ‹Loc _ _ _ _ _ _ _›))

/-- The side conditions of a rule: the local state from the context, the computed facts, the
evaluations, the computed values. -/
macro "csp_side" : tactic => `(tactic| (
  all_goals try csp_loc
  all_goals try decide
  all_goals try csp_eval
  all_goals try rfl))

/-- A whole simple expression, evaluated in one step. -/
macro "csp_simple" : tactic => `(tactic| focus (
  apply wp_simple rfl (by intro _ _ h; cases h)
  csp_side
  csp_norm))

/-- Assignment to a local: leaves `∀ m', Loc … m' vs' → Wp …`. -/
macro "csp_set" : tactic => `(tactic| focus (
  apply wp_set_loc_at rfl
  csp_side
  csp_norm))

/-- `x++` on a local: leaves `∀ m', Loc … m' vs' → Wp …`. -/
macro "csp_incr" : tactic => `(tactic| focus (
  apply wp_incr_loc_at rfl
  csp_side
  csp_norm))

/-- `r1 && r2` with `r1` simple (`wp_seqand_at`): leaves the goal on
`C (if b then (r2 : _Bool) else 0)` with `b` computed. -/
macro "csp_seqand" : tactic => `(tactic| focus (
  apply wp_seqand_at rfl
  csp_side
  csp_norm))

/-- `r1 || r2` with `r1` simple (`wp_seqor_at`). -/
macro "csp_seqor" : tactic => `(tactic| focus (
  apply wp_seqor_at rfl
  csp_side
  csp_norm))

/-- `(ty) r` from `&&` / `||` (`Eparen`) with `r` simple (`wp_paren_at`). -/
macro "csp_paren" : tactic => `(tactic| focus (
  apply wp_paren_at rfl
  csp_side
  csp_norm))

/-- `*p = r` / `a[i] = r` (a store through a pointer, `wp_storev_at`): leaves the permission
`Mem.validAccess m chunk b (Ptrofs.unsigned ofs) .Writable = true` and
`∀ m', Mem.store … = some m' → Wp …`. -/
macro "csp_store" : tactic => `(tactic| focus (
  apply wp_storev_at rfl (hnot := by intro _ _ h; cases h)
  csp_side
  all_goals csp_norm))

/-- `x op= r` on a local: leaves `∀ m', Loc … m' vs' → Wp …`. -/
macro "csp_assignop" : tactic => `(tactic| focus (
  apply wp_assignop_loc_at rfl
  csp_side
  csp_norm))

/-- `csp_set` keeping the store: leaves `∀ m', Loc … m' vs' → Mem.store … = some m' → Wp …`. -/
macro "csp_set'" : tactic => `(tactic| focus (
  apply wp_set_loc_at' rfl
  csp_side
  csp_norm))

/-- `csp_incr` keeping the store. -/
macro "csp_incr'" : tactic => `(tactic| focus (
  apply wp_incr_loc_at' rfl
  csp_side
  csp_norm))

/-- `csp_assignop` keeping the store. -/
macro "csp_assignop'" : tactic => `(tactic| focus (
  apply wp_assignop_loc_at' rfl
  csp_side
  csp_norm))

/-- The side conditions of `csp_int`: ranges (`UR`, `SR`, `InInt`) by `omega` from the context,
closed facts (`pow2 M = true`, `0 < w`) by `decide`. -/
macro "csp_range" : tactic => `(tactic| first
  | decide
  | (constructor <;> omega)
  | omega
  | (simp only [Int.reduceToNat, Nat.reduceSub, Nat.reducePow, Int.reducePow]
     constructor <;> omega)
  | fail "csp_range")

/-- The integer comparisons, arithmetic, bit operations and conversions of computed values, of
every width, back to mathematical integers (the simp set `csp_int_simp` of `WP/Ints.lean` and the
literal simprocs); the range side conditions are discharged by `csp_range`. -/
macro "csp_int" : tactic => `(tactic| (
  try simp (disch := csp_range) only [csp_int_simp, Int.reduceToNat, Nat.reducePow, Int.reducePow,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceNeg, Int.reduceMod, Int.reduceDiv,
    Int.reduceTDiv, Int.reduceTMod,
    Nat.reduceSub]))

/-- `csp_int` in a hypothesis. -/
macro "csp_int" " at " h:ident : tactic => `(tactic| (
  try simp (disch := csp_range) only [csp_int_simp, Int.reduceToNat, Nat.reducePow, Int.reducePow,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceNeg, Int.reduceMod, Int.reduceDiv,
    Int.reduceTDiv, Int.reduceTMod,
    Nat.reduceSub] at $h:ident))

/-- `return e;` to the `Kstop` of the call: leaves `∀ m', UnchangedOn … m₀ m' → Q t v m'`. -/
macro "csp_ret" : tactic => `(tactic| focus (
  try apply wp_det det_return_some
  first
  | apply wp_ret_loc ‹_› (by first | rfl | assumption) rfl
  | (csp_simple
     apply wp_ret_loc ‹_› (by first | rfl | assumption) rfl)
  csp_norm))

/-- A call of a function whose specification `hok` is proved: leaves the precondition and the
continuation (`∃ x, Pre … ∧ ∀ t₁ v m', Post … → UnchangedOn … → Wp …`). -/
macro "csp_call" hok:term : tactic => `(tactic| focus (
  refine' wp_call_ok rfl rfl ?_ ?_ ?_ ?_ $hok ?_
  csp_side
  csp_norm))

/-- `csp_call` for a callee of the current table (`wp_call_N`; `hok n hE` gives its contract at
index `n`). -/
macro "csp_call_N" hok:term : tactic => `(tactic| focus (
  refine' wp_call_N rfl rfl ?_ ?_ ?_ ?_ $hok ?_
  csp_side
  csp_norm))

/-- `decide +kernel`, except that the auxiliary theorem holding the kernel's decision is added like
the other declarations of the proof (asynchronously when `Elab.async` is on) instead of
synchronously: the same statement and the same proof term `of_decide_eq_true (Eq.refl true)`, checked
by the kernel, but the tactic does not wait for the kernel checks of the declarations before it in
the module (a synchronous addition must wait for them: it serialises the proofs of a module).  A
kernel rejection is reported as an error of the declaration, as for any theorem. -/
elab "csp_decide_kernel" : tactic =>
  Lean.Elab.Tactic.closeMainGoalUsing `csp_decide_kernel fun expectedType _ => do
    let mut expectedType ← Lean.instantiateMVars expectedType
    if expectedType.hasFVar then expectedType ← Lean.Meta.zetaReduce expectedType
    if expectedType.hasMVar then
      throwError "csp_decide_kernel: expected type must not contain metavariables{Lean.indentExpr expectedType}"
    if expectedType.hasFVar then
      throwError "csp_decide_kernel: expected type must not contain free variables{Lean.indentExpr expectedType}"
    let pf ← Lean.Meta.mkDecideProof expectedType
    let levelsInType := (Lean.collectLevelParams {} expectedType).params
    let lemmaLevels := (← Lean.Elab.Term.getLevelNames).reverse.filter levelsInType.contains
    let lemmaName ← Lean.Meta.mkAuxLemma lemmaLevels expectedType pf
    return Lean.mkConst lemmaName (lemmaLevels.map .param)

end WP
end CsemDirect
end SafeCompCert
