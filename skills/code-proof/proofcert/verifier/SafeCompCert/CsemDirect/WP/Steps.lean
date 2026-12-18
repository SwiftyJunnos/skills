/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Redex
import SafeCompCert.CstrategyDeterminism

/-!
# `CsemWP`, part 3: deterministic strategy steps

`DetStep S ge s t s'`: `s` has the strategy step `s --t--> s'` and no other.  One lemma per
kind of state, its hypotheses being exactly the conditions under which `Csem` does not get
stuck there (defined operators and casts, valid loads and stores, a successful `free` at
return, a found label, ...):

* expressions (`det_expr_simple`, `det_assign`, `det_assignop`, `det_postincr`, `det_comma`,
  `det_paren`, `det_seqand_*`, `det_seqor_*`, `det_condition`, `det_call`), by the inversion
  lemmas of `WP/Redex.lean` and the determinism of simple evaluation
  (`CstrategyDeterminism`);
* values in the statement continuations (`det_val_do`, `det_val_if`, `det_val_while_*`,
  `det_val_dowhile_*`, `det_val_for_*`, `det_val_return`, `det_val_switch`) and the return to a
  caller (`det_returnstate`);
* statements (`det_do`, `det_seq`, `det_skip_seq`, ..., `det_goto`) and the entry of an internal
  function (`det_internal`).

The non-deterministic steps are the external calls (in expressions, `Ebuiltin`, and at call
states of external functions); they are handled by `WP/Call.lean`.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert
open CompCert.Cstrategy
open CompCert.CstrategyDeterminism

/-- `s` has exactly one strategy step, `s --t--> s'`. -/
def DetStep (S : ExtSpec) (ge : CGenv) (s : CState) (t : Trace) (s' : CState) : Prop :=
  Cstrategy.Step S ge s t s' ∧ ∀ t'' s'', Cstrategy.Step S ge s t'' s'' → t'' = t ∧ s'' = s'

/-! ## Determinism of the location primitives -/

theorem derefLoc_e0 {ge : CGenv} {ty : CType} {m : Mem} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} {t : Trace} {v : Val} (hvol : typeIsVolatile ty = false)
    (h : DerefLoc ge ty m b ofs bf t v) : t = E0 := by
  cases h <;> simp_all

theorem derefLoc_det {ge : CGenv} {ty : CType} {m : Mem} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} {t₁ t₂ : Trace} {v₁ v₂ : Val} (hvol : typeIsVolatile ty = false)
    (h₁ : DerefLoc ge ty m b ofs bf t₁ v₁) (h₂ : DerefLoc ge ty m b ofs bf t₂ v₂) :
    t₁ = t₂ ∧ v₁ = v₂ := by
  obtain rfl := derefLoc_e0 hvol h₁
  obtain rfl := derefLoc_e0 hvol h₂
  exact ⟨rfl, derefLoc_nonvolatile_deterministic hvol h₁ h₂⟩

theorem assignLoc_det {ge : CGenv} {ty : CType} {m : Mem} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} {v : Val} {t₁ t₂ : Trace} {m₁ m₂ : Mem} {v₁ v₂ : Val}
    (hvol : typeIsVolatile ty = false)
    (h₁ : AssignLoc ge ty m b ofs bf v t₁ m₁ v₁) (h₂ : AssignLoc ge ty m b ofs bf v t₂ m₂ v₂) :
    t₁ = t₂ ∧ m₁ = m₂ ∧ v₁ = v₂ := by
  cases h₁ with
  | assign_loc_value _ chunk _ hm _ hs =>
      cases h₂ with
      | assign_loc_value _ chunk' _ hm' _ hs' =>
          rw [hm] at hm'; cases hm'; rw [hs] at hs'; cases hs'; exact ⟨rfl, rfl, rfl⟩
      | assign_loc_volatile _ _ _ _ _ hv => rw [hvol] at hv; cases hv
      | assign_loc_copy _ _ _ _ hm' => rw [hm] at hm'; cases hm'
  | assign_loc_volatile _ _ _ _ _ hv => rw [hvol] at hv; cases hv
  | assign_loc_copy _ _ _ _ hm _ _ _ hl hs =>
      cases h₂ with
      | assign_loc_value _ _ _ hm' _ _ => rw [hm] at hm'; cases hm'
      | assign_loc_volatile _ _ _ _ hm' _ => rw [hm] at hm'; cases hm'
      | assign_loc_copy _ _ _ _ _ _ _ _ hl' hs' =>
          rw [hl] at hl'; cases hl'; rw [hs] at hs'; cases hs'; exact ⟨rfl, rfl, rfl⟩
  | assign_loc_bitfield _ _ _ _ _ _ _ hsb =>
      cases h₂ with
      | assign_loc_bitfield _ _ _ _ _ _ _ hsb' =>
          cases hsb with
          | store_bitfield_intro _ _ _ _ _ _ _ _ c _ _ _ _ _ _ _ hl hs =>
              cases hsb' with
              | store_bitfield_intro _ _ _ _ _ _ _ _ c' _ _ _ _ _ _ _ hl' hs' =>
                  rw [hl] at hl'; cases hl'; rw [hs] at hs'; cases hs'; exact ⟨rfl, rfl, rfl⟩

theorem allocVariables_det {ge : CGenv} {e : CEnv} {m : Mem} {vars : List (Ident × CType)}
    {e₁ e₂ : CEnv} {m₁ m₂ : Mem} (h₁ : AllocVariables ge e m vars e₁ m₁)
    (h₂ : AllocVariables ge e m vars e₂ m₂) : e₁ = e₂ ∧ m₁ = m₂ := by
  induction h₁ with
  | alloc_variables_nil => cases h₂; exact ⟨rfl, rfl⟩
  | alloc_variables_cons _ _ _ _ _ _ _ _ _ ha _ ih =>
      cases h₂ with
      | alloc_variables_cons _ _ _ _ _ _ _ _ _ ha' h' =>
          rw [ha] at ha'; cases ha'; exact ih h'

theorem bindParameters_det {ge : CGenv} {e : CEnv} {m : Mem} {params : List (Ident × CType)}
    {vl : List Val} {m₁ m₂ : Mem}
    (hvol : ∀ p ∈ params, typeIsVolatile p.2 = false)
    (h₁ : BindParameters ge e m params vl m₁) (h₂ : BindParameters ge e m params vl m₂) :
    m₁ = m₂ := by
  induction h₁ with
  | bind_parameters_nil => cases h₂; rfl
  | bind_parameters_cons _ id ty _ _ _ _ _ _ _ hg ha _ ih =>
      cases h₂ with
      | bind_parameters_cons _ _ _ _ _ _ _ _ _ _ hg' ha' h' =>
          rw [hg] at hg'; cases hg'
          obtain ⟨-, rfl, -⟩ := assignLoc_det (hvol _ List.mem_cons_self) ha ha'
          exact ih (fun p hp => hvol p (List.mem_cons_of_mem _ hp)) h'

/-! ## Expressions -/

section Expr

variable {S : ExtSpec} {ge : CGenv} {f : Function} {k : Cont} {e : CEnv} {m : Mem}

/-- A simple expression that is not a value is evaluated in one step. -/
theorem det_expr_simple {r : Expr} {v : Val} (hr : Simple r = true)
    (hnv : ∀ v ty, r ≠ .Eval v ty) (hev : EvalSimpleRvalue ge e m r v) :
    DetStep S ge (.ExprState f r k e m) E0 (.ExprState f (.Eval v r.typeof) k e m) := by
  refine ⟨.inl (.step_expr f r k e m v _ hev ?_ rfl), fun t'' s'' h => ?_⟩
  · cases r <;> simp_all
  · obtain ⟨v', hev', rfl, rfl⟩ := step_simple_inv hr hnv h
    rw [evalSimpleRvalue_deterministic hev' hev]
    exact ⟨rfl, rfl⟩

theorem det_assign {C : Expr → Expr} {l r : Expr} {ty : CType} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} {v v1 : Val} {m' : Mem} {v' : Val}
    (hC : Leftcontext .RV .RV C) (hl : EvalSimpleLvalue ge e m l b ofs bf)
    (hr : EvalSimpleRvalue ge e m r v) (hc : semCast v r.typeof l.typeof m = some v1)
    (ha : AssignLoc ge l.typeof m b ofs bf v1 E0 m' v') (hvol : typeIsVolatile l.typeof = false)
    (hty : ty = l.typeof) :
    DetStep S ge (.ExprState f (C (.Eassign l r ty)) k e m) E0
      (.ExprState f (C (.Eval v' ty)) k e m') := by
  refine ⟨.inl (.step_assign f C l r ty k e m b ofs bf v v1 E0 m' v' hC hl hr hc ha hty),
    fun t'' s'' h => ?_⟩
  cases step_ctx_inv (a := (.Eassign l r ty)) hC ⟨hl.isSimple, hr.isSimple⟩ h with
  | assign _ _ _ b₂ ofs₂ bf₂ v₂ v₁₂ t₂ m₂ v₂' hl₂ hr₂ hc₂ ha₂ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := evalSimpleLvalue_deterministic hl₂ hl
      obtain rfl := evalSimpleRvalue_deterministic hr₂ hr
      rw [hc] at hc₂; cases hc₂
      obtain ⟨rfl, rfl, rfl⟩ := assignLoc_det hvol ha₂ ha
      exact ⟨rfl, rfl⟩

theorem det_assignop {C : Expr → Expr} {op : BinaryOperation} {l r : Expr} {tyres ty : CType}
    {b : Block} {ofs : Ptrofs} {bf : Bitfield} {v1 v2 v3 v4 : Val} {m' : Mem} {v' : Val}
    (hC : Leftcontext .RV .RV C) (hl : EvalSimpleLvalue ge e m l b ofs bf)
    (hd : DerefLoc ge l.typeof m b ofs bf E0 v1) (hr : EvalSimpleRvalue ge e m r v2)
    (hop : semBinaryOperation ge.genvCenv op v1 l.typeof v2 r.typeof m = some v3)
    (hc : semCast v3 tyres l.typeof m = some v4)
    (ha : AssignLoc ge l.typeof m b ofs bf v4 E0 m' v') (hvol : typeIsVolatile l.typeof = false)
    (hty : ty = l.typeof) :
    DetStep S ge (.ExprState f (C (.Eassignop op l r tyres ty)) k e m) E0
      (.ExprState f (C (.Eval v' ty)) k e m') := by
  refine ⟨.inl (.step_assignop f C op l r tyres ty k e m b ofs bf v1 v2 v3 v4 E0 E0 m' v' E0
    hC hl hd hr hop hc ha hty rfl), fun t'' s'' h => ?_⟩
  cases step_ctx_inv (a := (.Eassignop op l r tyres ty)) hC ⟨hl.isSimple, hr.isSimple⟩ h with
  | assignop _ _ _ _ _ b₂ ofs₂ bf₂ w1 w2 w3 w4 t1 t2 m₂ w' hl₂ hd₂ hr₂ hop₂ hc₂ ha₂ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := evalSimpleLvalue_deterministic hl₂ hl
      obtain ⟨rfl, rfl⟩ := derefLoc_det hvol hd₂ hd
      obtain rfl := evalSimpleRvalue_deterministic hr₂ hr
      rw [hop] at hop₂; cases hop₂
      rw [hc] at hc₂; cases hc₂
      obtain ⟨rfl, rfl, rfl⟩ := assignLoc_det hvol ha₂ ha
      exact ⟨rfl, rfl⟩
  | assignop_stuck _ _ _ _ _ b₂ ofs₂ bf₂ w1 w2 t hl₂ hd₂ hr₂ hst _ =>
      obtain ⟨rfl, rfl, rfl⟩ := evalSimpleLvalue_deterministic hl₂ hl
      obtain ⟨rfl, rfl⟩ := derefLoc_det hvol hd₂ hd
      obtain rfl := evalSimpleRvalue_deterministic hr₂ hr
      rw [hop] at hst; simp only [hc] at hst
      exact (hst _ _ _ ha).elim

theorem det_postincr {C : Expr → Expr} {id : IncrOrDecr} {l : Expr} {ty : CType}
    {b : Block} {ofs : Ptrofs} {bf : Bitfield} {v1 v2 v3 : Val} {m' : Mem} {v' : Val}
    (hC : Leftcontext .RV .RV C) (hl : EvalSimpleLvalue ge e m l b ofs bf)
    (hd : DerefLoc ge ty m b ofs bf E0 v1)
    (hi : semIncrdecr ge.genvCenv id v1 ty m = some v2)
    (hc : semCast v2 (incrdecrType ty) ty m = some v3)
    (ha : AssignLoc ge ty m b ofs bf v3 E0 m' v') (hvol : typeIsVolatile ty = false)
    (hty : ty = l.typeof) :
    DetStep S ge (.ExprState f (C (.Epostincr id l ty)) k e m) E0
      (.ExprState f (C (.Eval v1 ty)) k e m') := by
  refine ⟨.inl (.step_postincr f C id l ty k e m b ofs bf v1 v2 v3 E0 E0 m' v' E0
    hC hl hd hi hc ha hty rfl), fun t'' s'' h => ?_⟩
  cases step_ctx_inv (a := (.Epostincr id l ty)) hC hl.isSimple h with
  | postincr _ _ _ b₂ ofs₂ bf₂ w1 w2 w3 t1 t2 m₂ w' hl₂ hd₂ hi₂ hc₂ ha₂ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := evalSimpleLvalue_deterministic hl₂ hl
      obtain ⟨rfl, rfl⟩ := derefLoc_det hvol hd₂ hd
      rw [hi] at hi₂; cases hi₂
      rw [hc] at hc₂; cases hc₂
      obtain ⟨rfl, rfl, rfl⟩ := assignLoc_det hvol ha₂ ha
      exact ⟨rfl, rfl⟩
  | postincr_stuck _ _ _ b₂ ofs₂ bf₂ w1 t hl₂ hd₂ hst _ =>
      obtain ⟨rfl, rfl, rfl⟩ := evalSimpleLvalue_deterministic hl₂ hl
      obtain ⟨rfl, rfl⟩ := derefLoc_det hvol hd₂ hd
      rw [hi] at hst; simp only [hc] at hst
      exact (hst _ _ _ (hty ▸ ha)).elim

theorem det_comma {C : Expr → Expr} {r1 r2 : Expr} {ty : CType} {v : Val}
    (hC : Leftcontext .RV .RV C) (hr : EvalSimpleRvalue ge e m r1 v) (hty : ty = r2.typeof) :
    DetStep S ge (.ExprState f (C (.Ecomma r1 r2 ty)) k e m) E0 (.ExprState f (C r2) k e m) := by
  refine ⟨.inl (.step_comma f C r1 r2 ty k e m v hC hr hty), fun t'' s'' h => ?_⟩
  cases step_ctx_inv (a := (.Ecomma r1 r2 ty)) hC hr.isSimple h with
  | comma => exact ⟨rfl, rfl⟩

theorem det_paren {C : Expr → Expr} {r : Expr} {tycast ty : CType} {v1 v : Val}
    (hC : Leftcontext .RV .RV C) (hr : EvalSimpleRvalue ge e m r v1)
    (hc : semCast v1 r.typeof tycast m = some v) :
    DetStep S ge (.ExprState f (C (.Eparen r tycast ty)) k e m) E0
      (.ExprState f (C (.Eval v ty)) k e m) := by
  refine ⟨.inl (.step_paren f C r tycast ty k e m v1 v hC hr hc), fun t'' s'' h => ?_⟩
  cases step_ctx_inv (a := (.Eparen r tycast ty)) hC hr.isSimple h with
  | paren _ _ _ w1 w hr₂ hc₂ =>
      obtain rfl := evalSimpleRvalue_deterministic hr₂ hr
      rw [hc] at hc₂; cases hc₂; exact ⟨rfl, rfl⟩

theorem det_seqand_true {C : Expr → Expr} {r1 r2 : Expr} {ty : CType} {v : Val}
    (hC : Leftcontext .RV .RV C) (hr : EvalSimpleRvalue ge e m r1 v)
    (hb : boolVal v r1.typeof m = some true) :
    DetStep S ge (.ExprState f (C (.Eseqand r1 r2 ty)) k e m) E0
      (.ExprState f (C (.Eparen r2 typeBool ty)) k e m) := by
  refine ⟨.inl (.step_seqand_true f C r1 r2 ty k e m v hC hr hb), fun t'' s'' h => ?_⟩
  cases step_ctx_inv (a := (.Eseqand r1 r2 ty)) hC hr.isSimple h with
  | seqand_true => exact ⟨rfl, rfl⟩
  | seqand_false _ _ _ w hr₂ hb₂ =>
      obtain rfl := evalSimpleRvalue_deterministic hr₂ hr; rw [hb] at hb₂; cases hb₂

theorem det_seqand_false {C : Expr → Expr} {r1 r2 : Expr} {ty : CType} {v : Val}
    (hC : Leftcontext .RV .RV C) (hr : EvalSimpleRvalue ge e m r1 v)
    (hb : boolVal v r1.typeof m = some false) :
    DetStep S ge (.ExprState f (C (.Eseqand r1 r2 ty)) k e m) E0
      (.ExprState f (C (.Eval (.Vint 0) ty)) k e m) := by
  refine ⟨.inl (.step_seqand_false f C r1 r2 ty k e m v hC hr hb), fun t'' s'' h => ?_⟩
  cases step_ctx_inv (a := (.Eseqand r1 r2 ty)) hC hr.isSimple h with
  | seqand_false => exact ⟨rfl, rfl⟩
  | seqand_true _ _ _ w hr₂ hb₂ =>
      obtain rfl := evalSimpleRvalue_deterministic hr₂ hr; rw [hb] at hb₂; cases hb₂

theorem det_seqor_true {C : Expr → Expr} {r1 r2 : Expr} {ty : CType} {v : Val}
    (hC : Leftcontext .RV .RV C) (hr : EvalSimpleRvalue ge e m r1 v)
    (hb : boolVal v r1.typeof m = some true) :
    DetStep S ge (.ExprState f (C (.Eseqor r1 r2 ty)) k e m) E0
      (.ExprState f (C (.Eval (.Vint 1) ty)) k e m) := by
  refine ⟨.inl (.step_seqor_true f C r1 r2 ty k e m v hC hr hb), fun t'' s'' h => ?_⟩
  cases step_ctx_inv (a := (.Eseqor r1 r2 ty)) hC hr.isSimple h with
  | seqor_true => exact ⟨rfl, rfl⟩
  | seqor_false _ _ _ w hr₂ hb₂ =>
      obtain rfl := evalSimpleRvalue_deterministic hr₂ hr; rw [hb] at hb₂; cases hb₂

theorem det_seqor_false {C : Expr → Expr} {r1 r2 : Expr} {ty : CType} {v : Val}
    (hC : Leftcontext .RV .RV C) (hr : EvalSimpleRvalue ge e m r1 v)
    (hb : boolVal v r1.typeof m = some false) :
    DetStep S ge (.ExprState f (C (.Eseqor r1 r2 ty)) k e m) E0
      (.ExprState f (C (.Eparen r2 typeBool ty)) k e m) := by
  refine ⟨.inl (.step_seqor_false f C r1 r2 ty k e m v hC hr hb), fun t'' s'' h => ?_⟩
  cases step_ctx_inv (a := (.Eseqor r1 r2 ty)) hC hr.isSimple h with
  | seqor_false => exact ⟨rfl, rfl⟩
  | seqor_true _ _ _ w hr₂ hb₂ =>
      obtain rfl := evalSimpleRvalue_deterministic hr₂ hr; rw [hb] at hb₂; cases hb₂

theorem det_condition {C : Expr → Expr} {r1 r2 r3 : Expr} {ty : CType} {v : Val} {b : Bool}
    (hC : Leftcontext .RV .RV C) (hr : EvalSimpleRvalue ge e m r1 v)
    (hb : boolVal v r1.typeof m = some b) :
    DetStep S ge (.ExprState f (C (.Econdition r1 r2 r3 ty)) k e m) E0
      (.ExprState f (C (.Eparen (if b then r2 else r3) ty ty)) k e m) := by
  refine ⟨.inl (.step_condition f C r1 r2 r3 ty k e m v b hC hr hb), fun t'' s'' h => ?_⟩
  cases step_ctx_inv (a := (.Econdition r1 r2 r3 ty)) hC hr.isSimple h with
  | condition _ _ _ _ w b' hr₂ hb₂ =>
      obtain rfl := evalSimpleRvalue_deterministic hr₂ hr; rw [hb] at hb₂; cases hb₂
      exact ⟨rfl, rfl⟩

theorem det_call {C : Expr → Expr} {rf : Expr} {rargs : Exprlist} {ty : CType}
    {targs : List CType} {tres : CType} {cconv : CallingConvention} {vf : Val}
    {vargs : List Val} {fd : CFundefC}
    (hC : Leftcontext .RV .RV C) (hcl : classifyFun rf.typeof = .f targs tres cconv)
    (hrf : EvalSimpleRvalue ge e m rf vf) (hargs : EvalSimpleList ge e m rargs targs vargs)
    (hfd : Genv.findFunct ge.genvGenv vf = some fd)
    (hty : typeOfFundef fd = .Tfunction targs tres cconv) :
    DetStep S ge (.ExprState f (C (.Ecall rf rargs ty)) k e m) E0
      (.Callstate fd vargs (.Kcall f e C ty k) m) := by
  refine ⟨.inl (.step_call f C rf rargs ty k e m targs tres cconv vf vargs fd hC hcl hrf hargs
    hfd hty), fun t'' s'' h => ?_⟩
  cases step_ctx_inv (a := (.Ecall rf rargs ty)) hC ⟨hrf.isSimple, hargs.isSimpleList⟩ h with
  | call _ _ _ targs₂ tres₂ cconv₂ vf₂ vargs₂ fd₂ hcl₂ hrf₂ hargs₂ hfd₂ _ =>
      rw [hcl] at hcl₂; cases hcl₂
      obtain rfl := evalSimpleRvalue_deterministic hrf₂ hrf
      obtain rfl := evalSimpleList_deterministic hargs₂ hargs
      rw [hfd] at hfd₂; cases hfd₂
      exact ⟨rfl, rfl⟩

end Expr

/-! ## Values in statement continuations, returns -/

section Val

variable {S : ExtSpec} {ge : CGenv} {f : Function} {e : CEnv} {m : Mem} {v : Val} {ty : CType}

/-- Uniqueness of the statement step from a value (cases on `Sstep`). -/
macro "val_uniq" : tactic => `(tactic| (
  intro t'' s'' h
  have h := step_val_inv h
  cases h <;> simp_all))

theorem det_val_do {k : Cont} :
    DetStep S ge (.ExprState f (.Eval v ty) (.Kdo k) e m) E0 (.State f .Sskip k e m) :=
  ⟨.inr (.step_do_2 f v ty k e m), by val_uniq⟩

theorem det_val_if {s1 s2 : Statement} {k : Cont} {b : Bool} (hb : boolVal v ty m = some b) :
    DetStep S ge (.ExprState f (.Eval v ty) (.Kifthenelse s1 s2 k) e m) E0
      (.State f (if b then s1 else s2) k e m) :=
  ⟨.inr (.step_ifthenelse_2 f v ty s1 s2 k e m b hb), by val_uniq⟩

theorem det_val_while_true {x : Expr} {s : Statement} {k : Cont}
    (hb : boolVal v ty m = some true) :
    DetStep S ge (.ExprState f (.Eval v ty) (.Kwhile1 x s k) e m) E0
      (.State f s (.Kwhile2 x s k) e m) :=
  ⟨.inr (.step_while_true f v ty x s k e m hb), by val_uniq⟩

theorem det_val_while_false {x : Expr} {s : Statement} {k : Cont}
    (hb : boolVal v ty m = some false) :
    DetStep S ge (.ExprState f (.Eval v ty) (.Kwhile1 x s k) e m) E0 (.State f .Sskip k e m) :=
  ⟨.inr (.step_while_false f v ty x s k e m hb), by val_uniq⟩

theorem det_val_dowhile_true {x : Expr} {s : Statement} {k : Cont}
    (hb : boolVal v ty m = some true) :
    DetStep S ge (.ExprState f (.Eval v ty) (.Kdowhile2 x s k) e m) E0
      (.State f (.Sdowhile x s) k e m) :=
  ⟨.inr (.step_dowhile_true f v ty x s k e m hb), by val_uniq⟩

theorem det_val_dowhile_false {x : Expr} {s : Statement} {k : Cont}
    (hb : boolVal v ty m = some false) :
    DetStep S ge (.ExprState f (.Eval v ty) (.Kdowhile2 x s k) e m) E0
      (.State f .Sskip k e m) :=
  ⟨.inr (.step_dowhile_false f v ty x s k e m hb), by val_uniq⟩

theorem det_val_for_true {a2 : Expr} {a3 s : Statement} {k : Cont}
    (hb : boolVal v ty m = some true) :
    DetStep S ge (.ExprState f (.Eval v ty) (.Kfor2 a2 a3 s k) e m) E0
      (.State f s (.Kfor3 a2 a3 s k) e m) :=
  ⟨.inr (.step_for_true f v ty a2 a3 s k e m hb), by val_uniq⟩

theorem det_val_for_false {a2 : Expr} {a3 s : Statement} {k : Cont}
    (hb : boolVal v ty m = some false) :
    DetStep S ge (.ExprState f (.Eval v ty) (.Kfor2 a2 a3 s k) e m) E0 (.State f .Sskip k e m) :=
  ⟨.inr (.step_for_false f v ty a2 a3 s k e m hb), by val_uniq⟩

theorem det_val_return {k : Cont} {v2 : Val} {m' : Mem}
    (hc : semCast v ty f.fnReturn m = some v2)
    (hfree : Mem.freeList m (blocksOfEnv ge e) = some m') :
    DetStep S ge (.ExprState f (.Eval v ty) (.Kreturn k) e m) E0
      (.Returnstate v2 (callCont k) m') :=
  ⟨.inr (.step_return_2 f v ty k e m v2 m' hc hfree), by val_uniq⟩

theorem det_val_switch {sl : LabeledStatements} {k : Cont} {n : Int}
    (hn : semSwitchArg v ty = some n) :
    DetStep S ge (.ExprState f (.Eval v ty) (.Kswitch1 sl k) e m) E0
      (.State f (seqOfLabeledStatement (selectSwitch n sl)) (.Kswitch2 k) e m) :=
  ⟨.inr (.step_expr_switch f ty sl k e m v n hn), by val_uniq⟩

/-- Return of a callee to its caller: the value is plugged into the caller's context. -/
theorem det_returnstate {C : Expr → Expr} {k : Cont} :
    DetStep S ge (.Returnstate v (.Kcall f e C ty k) m) E0 (.ExprState f (C (.Eval v ty)) k e m) := by
  refine ⟨.inr (.step_returnstate v f e C ty k m), fun t'' s'' h => ?_⟩
  rcases h with h | h <;> cases h; exact ⟨rfl, rfl⟩

end Val

/-! ## Statements -/

section Stmt

variable {S : ExtSpec} {ge : CGenv} {f : Function} {e : CEnv} {m : Mem}

/-- Uniqueness of a statement step (cases on both step relations). -/
macro "stmt_uniq" : tactic => `(tactic| (
  intro t'' s'' h
  rcases h with h | h <;> cases h <;> simp_all [isCallCont]))

theorem det_do {x : Expr} {k : Cont} :
    DetStep S ge (.State f (.Sdo x) k e m) E0 (.ExprState f x (.Kdo k) e m) :=
  ⟨.inr (.step_do_1 f x k e m), by stmt_uniq⟩

theorem det_seq {s1 s2 : Statement} {k : Cont} :
    DetStep S ge (.State f (.Ssequence s1 s2) k e m) E0 (.State f s1 (.Kseq s2 k) e m) :=
  ⟨.inr (.step_seq f s1 s2 k e m), by stmt_uniq⟩

theorem det_skip_seq {s : Statement} {k : Cont} :
    DetStep S ge (.State f .Sskip (.Kseq s k) e m) E0 (.State f s k e m) :=
  ⟨.inr (.step_skip_seq f s k e m), by stmt_uniq⟩

theorem det_continue_seq {s : Statement} {k : Cont} :
    DetStep S ge (.State f .Scontinue (.Kseq s k) e m) E0 (.State f .Scontinue k e m) :=
  ⟨.inr (.step_continue_seq f s k e m), by stmt_uniq⟩

theorem det_break_seq {s : Statement} {k : Cont} :
    DetStep S ge (.State f .Sbreak (.Kseq s k) e m) E0 (.State f .Sbreak k e m) :=
  ⟨.inr (.step_break_seq f s k e m), by stmt_uniq⟩

theorem det_if {a : Expr} {s1 s2 : Statement} {k : Cont} :
    DetStep S ge (.State f (.Sifthenelse a s1 s2) k e m) E0
      (.ExprState f a (.Kifthenelse s1 s2 k) e m) :=
  ⟨.inr (.step_ifthenelse_1 f a s1 s2 k e m), by stmt_uniq⟩

theorem det_while {x : Expr} {s : Statement} {k : Cont} :
    DetStep S ge (.State f (.Swhile x s) k e m) E0 (.ExprState f x (.Kwhile1 x s k) e m) :=
  ⟨.inr (.step_while f x s k e m), by stmt_uniq⟩

theorem det_skip_while {x : Expr} {s : Statement} {k : Cont} :
    DetStep S ge (.State f .Sskip (.Kwhile2 x s k) e m) E0 (.State f (.Swhile x s) k e m) :=
  ⟨.inr (.step_skip_or_continue_while f .Sskip x s k e m (.inl rfl)), by stmt_uniq⟩

theorem det_continue_while {x : Expr} {s : Statement} {k : Cont} :
    DetStep S ge (.State f .Scontinue (.Kwhile2 x s k) e m) E0 (.State f (.Swhile x s) k e m) :=
  ⟨.inr (.step_skip_or_continue_while f .Scontinue x s k e m (.inr rfl)), by stmt_uniq⟩

theorem det_break_while {x : Expr} {s : Statement} {k : Cont} :
    DetStep S ge (.State f .Sbreak (.Kwhile2 x s k) e m) E0 (.State f .Sskip k e m) :=
  ⟨.inr (.step_break_while f x s k e m), by stmt_uniq⟩

theorem det_dowhile {x : Expr} {s : Statement} {k : Cont} :
    DetStep S ge (.State f (.Sdowhile x s) k e m) E0 (.State f s (.Kdowhile1 x s k) e m) :=
  ⟨.inr (.step_dowhile f x s k e m), by stmt_uniq⟩

theorem det_skip_dowhile {x : Expr} {s : Statement} {k : Cont} :
    DetStep S ge (.State f .Sskip (.Kdowhile1 x s k) e m) E0
      (.ExprState f x (.Kdowhile2 x s k) e m) :=
  ⟨.inr (.step_skip_or_continue_dowhile f .Sskip x s k e m (.inl rfl)), by stmt_uniq⟩

theorem det_continue_dowhile {x : Expr} {s : Statement} {k : Cont} :
    DetStep S ge (.State f .Scontinue (.Kdowhile1 x s k) e m) E0
      (.ExprState f x (.Kdowhile2 x s k) e m) :=
  ⟨.inr (.step_skip_or_continue_dowhile f .Scontinue x s k e m (.inr rfl)), by stmt_uniq⟩

theorem det_break_dowhile {x : Expr} {s : Statement} {k : Cont} :
    DetStep S ge (.State f .Sbreak (.Kdowhile1 x s k) e m) E0 (.State f .Sskip k e m) :=
  ⟨.inr (.step_break_dowhile f x s k e m), by stmt_uniq⟩

theorem det_for_start {a1 : Statement} {a2 : Expr} {a3 s : Statement} {k : Cont}
    (h1 : a1 ≠ .Sskip) :
    DetStep S ge (.State f (.Sfor a1 a2 a3 s) k e m) E0
      (.State f a1 (.Kseq (.Sfor .Sskip a2 a3 s) k) e m) :=
  ⟨.inr (.step_for_start f a1 a2 a3 s k e m h1), by stmt_uniq⟩

theorem det_for {a2 : Expr} {a3 s : Statement} {k : Cont} :
    DetStep S ge (.State f (.Sfor .Sskip a2 a3 s) k e m) E0
      (.ExprState f a2 (.Kfor2 a2 a3 s k) e m) :=
  ⟨.inr (.step_for f a2 a3 s k e m), by stmt_uniq⟩

theorem det_skip_for3 {a2 : Expr} {a3 s : Statement} {k : Cont} :
    DetStep S ge (.State f .Sskip (.Kfor3 a2 a3 s k) e m) E0
      (.State f a3 (.Kfor4 a2 a3 s k) e m) :=
  ⟨.inr (.step_skip_or_continue_for3 f .Sskip a2 a3 s k e m (.inl rfl)), by stmt_uniq⟩

theorem det_continue_for3 {a2 : Expr} {a3 s : Statement} {k : Cont} :
    DetStep S ge (.State f .Scontinue (.Kfor3 a2 a3 s k) e m) E0
      (.State f a3 (.Kfor4 a2 a3 s k) e m) :=
  ⟨.inr (.step_skip_or_continue_for3 f .Scontinue a2 a3 s k e m (.inr rfl)), by stmt_uniq⟩

theorem det_break_for3 {a2 : Expr} {a3 s : Statement} {k : Cont} :
    DetStep S ge (.State f .Sbreak (.Kfor3 a2 a3 s k) e m) E0 (.State f .Sskip k e m) :=
  ⟨.inr (.step_break_for3 f a2 a3 s k e m), by stmt_uniq⟩

theorem det_skip_for4 {a2 : Expr} {a3 s : Statement} {k : Cont} :
    DetStep S ge (.State f .Sskip (.Kfor4 a2 a3 s k) e m) E0
      (.State f (.Sfor .Sskip a2 a3 s) k e m) :=
  ⟨.inr (.step_skip_for4 f a2 a3 s k e m), by stmt_uniq⟩

theorem det_return_none {k : Cont} {m' : Mem}
    (hfree : Mem.freeList m (blocksOfEnv ge e) = some m') :
    DetStep S ge (.State f (.Sreturn none) k e m) E0 (.Returnstate .Vundef (callCont k) m') :=
  ⟨.inr (.step_return_0 f k e m m' hfree), by stmt_uniq⟩

theorem det_return_some {x : Expr} {k : Cont} :
    DetStep S ge (.State f (.Sreturn (some x)) k e m) E0 (.ExprState f x (.Kreturn k) e m) :=
  ⟨.inr (.step_return_1 f x k e m), by stmt_uniq⟩

theorem det_skip_call {k : Cont} {m' : Mem} (hk : isCallCont k = true)
    (hfree : Mem.freeList m (blocksOfEnv ge e) = some m') :
    DetStep S ge (.State f .Sskip k e m) E0 (.Returnstate .Vundef k m') := by
  refine ⟨.inr (.step_skip_call f k e m m' hk hfree), ?_⟩
  intro t'' s'' h
  rcases h with h | h
  · cases h
  · cases h <;> simp_all [isCallCont]

theorem det_switch {x : Expr} {sl : LabeledStatements} {k : Cont} :
    DetStep S ge (.State f (.Sswitch x sl) k e m) E0 (.ExprState f x (.Kswitch1 sl k) e m) :=
  ⟨.inr (.step_switch f x sl k e m), by stmt_uniq⟩

theorem det_skip_switch {k : Cont} :
    DetStep S ge (.State f .Sskip (.Kswitch2 k) e m) E0 (.State f .Sskip k e m) :=
  ⟨.inr (.step_skip_break_switch f .Sskip k e m (.inl rfl)), by stmt_uniq⟩

theorem det_break_switch {k : Cont} :
    DetStep S ge (.State f .Sbreak (.Kswitch2 k) e m) E0 (.State f .Sskip k e m) :=
  ⟨.inr (.step_skip_break_switch f .Sbreak k e m (.inr rfl)), by stmt_uniq⟩

theorem det_continue_switch {k : Cont} :
    DetStep S ge (.State f .Scontinue (.Kswitch2 k) e m) E0 (.State f .Scontinue k e m) :=
  ⟨.inr (.step_continue_switch f k e m), by stmt_uniq⟩

theorem det_label {lbl : Label} {s : Statement} {k : Cont} :
    DetStep S ge (.State f (.Slabel lbl s) k e m) E0 (.State f s k e m) :=
  ⟨.inr (.step_label f lbl s k e m), by stmt_uniq⟩

theorem det_goto {lbl : Label} {k : Cont} {s' : Statement} {k' : Cont}
    (hl : findLabel lbl f.fnBody (callCont k) = some (s', k')) :
    DetStep S ge (.State f (.Sgoto lbl) k e m) E0 (.State f s' k' e m) :=
  ⟨.inr (.step_goto f lbl k e m s' k' hl), by stmt_uniq⟩

/-- **Entry of an internal function**: allocation of the parameters and locals, binding of the
arguments. -/
theorem det_internal {vargs : List Val} {k : Cont} {e : CEnv} {m m1 m2 : Mem}
    (hnorep : ListNorepet (varNames f.fnParams ++ varNames f.fnVars))
    (ha : AllocVariables ge emptyEnv m (f.fnParams ++ f.fnVars) e m1)
    (hb : BindParameters ge e m1 f.fnParams vargs m2)
    (hvol : ∀ p ∈ f.fnParams, typeIsVolatile p.2 = false) :
    DetStep S ge (.Callstate (.Internal f) vargs k m) E0 (.State f f.fnBody k e m2) := by
  refine ⟨.inr (.step_internal_function f vargs k m e m1 m2 hnorep ha hb), ?_⟩
  intro t'' s'' h
  rcases h with h | h
  · cases h
  · cases h with
    | step_internal_function _ _ _ _ e' m1' m2' _ ha' hb' =>
        obtain ⟨rfl, rfl⟩ := allocVariables_det ha' ha
        obtain rfl := bindParameters_det hvol hb' hb
        exact ⟨rfl, rfl⟩

end Stmt

end WP
end CsemDirect
end SafeCompCert
