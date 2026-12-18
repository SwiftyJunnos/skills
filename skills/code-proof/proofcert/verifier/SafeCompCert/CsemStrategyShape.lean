/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemConfluence
import SafeCompCert.ConfluentReflection
import SafeCompCert.CsemPositions

/-!
# Shape of Cstrategy transitions in Csem: shared vocabulary

Definitions and lemmas shared with the R2 shape theorem
(`CsemStrategyShapeR2.t_shape2_of_program`):

* `PS`, pure Csem executions, and the `Shape` conclusion of the reflection
  package's `t_shape` obligation: a Cstrategy transition expands in Csem to
  `P* · h · P*`, where `P` is the pure transition relation of `CsemPureStep`,
  and every impure Csem transition from the state before `h` is also a
  Cstrategy transition, up to further pure steps;
* simple evaluations are sequences of pure steps (`EvalSimpleRvalue.psteps`);
* auxiliary facts on silent steps (`assignLoc_silent`, `castArguments_det`,
  `no_estep_val`, ...).

The pre-R2 shape theorem (which relied on the mixed diamond of the old
discipline) was removed at the R2 switch.
-/

namespace SafeCompCert
namespace CsemStrategyShape

open CompCert
open CompCert.Smallstep
open WfCsemStrategy
open VerifierWFProofs
open CsemPureStep
open CsemPositions
open CsemConfluence

variable {S : ExtSpec} {ge : CGenv}

/-- Pure Csem executions. -/
abbrev PS (S : ExtSpec) (ge : CGenv) : CState → CState → Prop :=
  ConfluentReflection.PStar (PStep S ge)

theorem ps_trans {s₁ s₂ s₃ : CState} (h1 : PS S ge s₁ s₂) (h2 : PS S ge s₂ s₃) :
    PS S ge s₁ s₃ := by
  induction h1 with
  | refl => exact h2
  | step hp _ ih => exact .step hp (ih h2)

theorem ps_one {s s' : CState} (h : PStep S ge s s') : PS S ge s s' :=
  .step h (.refl _)

theorem ps_lred {f : Function} {a a' : Expr} {k : Cont} {e : CEnv} {m m' : Mem}
    {C : Expr → Expr} (hr : Lred ge e a m a' m') (hC : Context .LV .RV C) :
    PS S ge (.ExprState f (C a) k e m) (.ExprState f (C a') k e m') :=
  ps_one (.red C f a k e m a' m' .LV hC (.lred hr))

theorem ps_rred {f : Function} {a a' : Expr} {k : Cont} {e : CEnv} {m m' : Mem}
    {C : Expr → Expr} (hr : Rred S ge a m E0 a' m') (hb : ¬ IsBuiltin a)
    (hC : Context .RV .RV C) :
    PS S ge (.ExprState f (C a) k e m) (.ExprState f (C a') k e m') :=
  ps_one (.red C f a k e m a' m' .RV hC (.rred hr hb))

/-! ## Simple evaluations are pure -/

theorem EvalSimpleRvalue.psteps {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} {a : Expr} {v : Val}
    (h : Cstrategy.EvalSimpleRvalue ge e m a v) : ∀ (C : Expr → Expr),
    Context .RV .RV C →
    PS S ge (.ExprState f (C a) k e m) (.ExprState f (C (.Eval v a.typeof)) k e m) := by
  induction h using Cstrategy.EvalSimpleRvalue.rec
    (motive_1 := fun a b ofs bf _ => ∀ (C : Expr → Expr),
      Context .LV .RV C →
      PS S ge (.ExprState f (C a) k e m)
        (.ExprState f (C (.Eloc b ofs bf a.typeof)) k e m)) with
  | esr_val => intro C hC; exact .refl _
  | esr_rvalof b ofs bf l ty v hL hty _ hderef ih =>
      intro C hC
      subst ty
      have hsteps := ih (fun x => C (.Evalof x l.typeof))
        (Cstrategy.Context.compose hC
          (.ctx_rvalof .LV (fun x => x) l.typeof (.ctx_top .LV)))
      have hlast : PS S ge
          (.ExprState f (C (.Evalof (.Eloc b ofs bf l.typeof) l.typeof)) k e m)
          (.ExprState f (C (.Eval v l.typeof)) k e m) :=
        ps_rred (.red_rvalof b ofs bf l.typeof m E0 v hderef) (by simp [IsBuiltin]) hC
      exact ps_trans hsteps hlast
  | esr_addrof b ofs l ty hL ih =>
      intro C hC
      have hsteps := ih (fun x => C (.Eaddrof x ty))
        (Cstrategy.Context.compose hC
          (.ctx_addrof .LV (fun x => x) ty (.ctx_top .LV)))
      have hlast : PS S ge
          (.ExprState f (C (.Eaddrof (.Eloc b ofs .Full l.typeof) ty)) k e m)
          (.ExprState f (C (.Eval (.Vptr b ofs) ty)) k e m) :=
        ps_rred (.red_addrof b ofs l.typeof ty m) (by simp [IsBuiltin]) hC
      exact ps_trans hsteps hlast
  | esr_unop op r ty v1 v _ hop ih =>
      intro C hC
      have hsteps := ih (fun x => C (.Eunop op x ty))
        (Cstrategy.Context.compose hC
          (.ctx_unop .RV (fun x => x) op ty (.ctx_top .RV)))
      have hlast : PS S ge
          (.ExprState f (C (.Eunop op (.Eval v1 r.typeof) ty)) k e m)
          (.ExprState f (C (.Eval v ty)) k e m) :=
        ps_rred (.red_unop op v1 r.typeof ty m v hop) (by simp [IsBuiltin]) hC
      exact ps_trans hsteps hlast
  | esr_binop op r1 r2 ty v1 v2 v _ _ hop ih1 ih2 =>
      intro C hC
      have hs1 := ih1 (fun x => C (.Ebinop op x r2 ty))
        (Cstrategy.Context.compose hC
          (.ctx_binop_left .RV (fun x => x) op r2 ty (.ctx_top .RV)))
      have hs2 := ih2 (fun x => C (.Ebinop op (.Eval v1 r1.typeof) x ty))
        (Cstrategy.Context.compose hC
          (.ctx_binop_right .RV (fun x => x) op (.Eval v1 r1.typeof) ty
          (.ctx_top .RV)))
      have hs3 : PS S ge
          (.ExprState f (C (.Ebinop op (.Eval v1 r1.typeof) (.Eval v2 r2.typeof) ty)) k e m)
          (.ExprState f (C (.Eval v ty)) k e m) :=
        ps_rred (.red_binop op v1 r1.typeof v2 r2.typeof ty m v hop)
          (by simp [IsBuiltin]) hC
      exact ps_trans hs1 (ps_trans hs2 hs3)
  | esr_cast ty r v1 v _ hcast ih =>
      intro C hC
      have hsteps := ih (fun x => C (.Ecast x ty))
        (Cstrategy.Context.compose hC
          (.ctx_cast .RV (fun x => x) ty (.ctx_top .RV)))
      have hlast : PS S ge
          (.ExprState f (C (.Ecast (.Eval v1 r.typeof) ty)) k e m)
          (.ExprState f (C (.Eval v ty)) k e m) :=
        ps_rred (.red_cast ty v1 r.typeof m v hcast) (by simp [IsBuiltin]) hC
      exact ps_trans hsteps hlast
  | esr_sizeof ty1 ty =>
      intro C hC
      exact ps_rred (.red_sizeof ty1 ty m) (by simp [IsBuiltin]) hC
  | esr_alignof ty1 ty =>
      intro C hC
      exact ps_rred (.red_alignof ty1 ty m) (by simp [IsBuiltin]) hC
  | esl_loc => exact .refl _
  | esl_var_local x ty b hget =>
      rename_i C hC
      exact ps_lred (.red_var_local x ty m b hget) hC
  | esl_var_global x ty b hnone hfind =>
      rename_i C hC
      exact ps_lred (.red_var_global x ty m b hnone hfind) hC
  | esl_deref r ty b ofs _ ih =>
      rename_i C hC
      have hsteps := ih (fun x => C (.Ederef x ty))
        (Cstrategy.Context.compose hC
          (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV)))
      have hlast : PS S ge
          (.ExprState f (C (.Ederef (.Eval (.Vptr b ofs) r.typeof) ty)) k e m)
          (.ExprState f (C (.Eloc b ofs .Full ty)) k e m) :=
        ps_lred (.red_deref b ofs r.typeof ty m) hC
      exact ps_trans hsteps hlast
  | esl_field_struct r fld ty b ofs id co attr delta bf _ hty hco hoff ih =>
      rename_i C hC
      have hsteps := ih (fun x => C (.Efield x fld ty))
        (Cstrategy.Context.compose hC
          (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV)))
      rw [hty] at hsteps
      have hlast : PS S ge
          (.ExprState f (C (.Efield (.Eval (.Vptr b ofs) (.Tstruct id attr)) fld ty)) k e m)
          (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m) :=
        ps_lred (.red_field_struct b ofs id co attr fld ty m delta bf hco hoff) hC
      exact ps_trans hsteps hlast
  | esl_field_union r fld ty b ofs id co attr delta bf _ hty hoff hco ih =>
      rename_i C hC
      have hsteps := ih (fun x => C (.Efield x fld ty))
        (Cstrategy.Context.compose hC
          (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV)))
      rw [hty] at hsteps
      have hlast : PS S ge
          (.ExprState f (C (.Efield (.Eval (.Vptr b ofs) (.Tunion id attr)) fld ty)) k e m)
          (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m) :=
        ps_lred (.red_field_union b ofs id co attr fld ty m delta bf hco hoff) hC
      exact ps_trans hsteps hlast

theorem EvalSimpleLvalue.psteps {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} {a : Expr} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} (h : Cstrategy.EvalSimpleLvalue ge e m a b ofs bf) (C : Expr → Expr)
    (hC : Context .LV .RV C) :
    PS S ge (.ExprState f (C a) k e m)
      (.ExprState f (C (.Eloc b ofs bf a.typeof)) k e m) := by
  cases h with
  | esl_loc => exact .refl _
  | esl_var_local x ty b hget =>
      exact ps_lred (.red_var_local x ty m b hget) hC
  | esl_var_global x ty b hnone hfind =>
      exact ps_lred (.red_var_global x ty m b hnone hfind) hC
  | esl_deref r ty b ofs hr =>
      have hsteps := EvalSimpleRvalue.psteps (S := S) (f := f) (k := k) hr
        (fun x => C (.Ederef x ty))
        (Cstrategy.Context.compose hC
          (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV)))
      have hlast : PS S ge
          (.ExprState f (C (.Ederef (.Eval (.Vptr b ofs) r.typeof) ty)) k e m)
          (.ExprState f (C (.Eloc b ofs .Full ty)) k e m) :=
        ps_lred (.red_deref b ofs r.typeof ty m) hC
      exact ps_trans hsteps hlast
  | esl_field_struct r fld ty b ofs id co attr delta bf hr hty hco hoff =>
      have hsteps := EvalSimpleRvalue.psteps (S := S) (f := f) (k := k) hr
        (fun x => C (.Efield x fld ty))
        (Cstrategy.Context.compose hC
          (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV)))
      rw [hty] at hsteps
      have hlast : PS S ge
          (.ExprState f (C (.Efield (.Eval (.Vptr b ofs) (.Tstruct id attr)) fld ty)) k e m)
          (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m) :=
        ps_lred (.red_field_struct b ofs id co attr fld ty m delta bf hco hoff) hC
      exact ps_trans hsteps hlast
  | esl_field_union r fld ty b ofs id co attr delta bf hr hty hoff hco =>
      have hsteps := EvalSimpleRvalue.psteps (S := S) (f := f) (k := k) hr
        (fun x => C (.Efield x fld ty))
        (Cstrategy.Context.compose hC
          (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV)))
      rw [hty] at hsteps
      have hlast : PS S ge
          (.ExprState f (C (.Efield (.Eval (.Vptr b ofs) (.Tunion id attr)) fld ty)) k e m)
          (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m) :=
        ps_lred (.red_field_union b ofs id co attr fld ty m delta bf hco hoff) hC
      exact ps_trans hsteps hlast

theorem EvalSimpleListRaw.psteps {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} {rl : Exprlist} {vs : List Val}
    (h : Cstrategy.EvalSimpleListRaw ge e m rl vs) (D : Exprlist → Expr)
    (hD : Cstrategy.ContextlistPrime D) :
    PS S ge (.ExprState f (D rl) k e m)
      (.ExprState f (D (Cstrategy.RvalList vs rl)) k e m) := by
  induction h generalizing D with
  | nil => exact .refl _
  | cons r rl v vl hr htail ih =>
      have hs1 := EvalSimpleRvalue.psteps (S := S) (f := f) (k := k) hr
        (fun x => D (.Econs x rl)) (hD.head rl)
      have hs2 := ih (fun tail => D (.Econs (.Eval v r.typeof) tail))
        (hD.tail (.Eval v r.typeof))
      exact ps_trans hs1 hs2

theorem EvalSimpleList.psteps {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} {rl : Exprlist} {tys : List CType}
    {vs : List Val} (h : Cstrategy.EvalSimpleList ge e m rl tys vs)
    (D : Exprlist → Expr) (hD : Cstrategy.ContextlistPrime D) :
    ∃ raw, CastArguments m (Cstrategy.RvalList raw rl) tys vs ∧
      PS S ge (.ExprState f (D rl) k e m)
        (.ExprState f (D (Cstrategy.RvalList raw rl)) k e m) := by
  obtain ⟨raw, hcast, hraw⟩ := h.toRaw
  exact ⟨raw, hcast, EvalSimpleListRaw.psteps (S := S) (f := f) (k := k) hraw D hD⟩

/-! ## Auxiliary facts -/

theorem pstep_rred {f : Function} {a a' : Expr} {k : Cont} {e : CEnv} {m m' : Mem}
    {C : Expr → Expr} (hr : Rred S ge a m E0 a' m') (hb : ¬ IsBuiltin a)
    (hC : Context .RV .RV C) :
    PStep S ge (.ExprState f (C a) k e m) (.ExprState f (C a') k e m') :=
  .red C f a k e m a' m' .RV hC (.rred hr hb)

theorem assignLoc_silent {ty : CType} {m : Mem} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} {v : Val} {t : Trace} {m' : Mem} {v' : Val}
    (hnv : typeIsVolatile ty = false) (ha : AssignLoc ge ty m b ofs bf v t m' v') :
    t = E0 := by
  cases ha <;> simp_all

theorem castArguments_det {m : Mem} {el : Exprlist} {tys : List CType}
    {l r : List Val} (hl : CastArguments m el tys l) (hr : CastArguments m el tys r) :
    l = r := by
  induction hl generalizing r with
  | cast_args_nil => cases hr; rfl
  | cast_args_cons value ty args targetTy types castValue leftTail
      castHead castTail ih =>
      cases hr with
      | cast_args_cons _ _ _ _ _ castValue' rightTail castHead' castTail' =>
          have hcast : castValue = castValue' := by grind
          subst castValue'
          rw [ih castTail']

/-- No Csem expression transition leaves an evaluated expression. -/
theorem no_estep_val {f : Function} {E : Expr} {k : Cont} {env : CEnv} {m : Mem}
    {t : Trace} {u : CState} (hv : IsVal E)
    (h : CompCert.Estep S ge (.ExprState f E k env m) t u) : False := by
  generalize hs : CState.ExprState f E k env m = s at h
  cases h with
  | step_lred C f' a k' env' m' a' m'' hl hC =>
      simp only [CState.ExprState.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact ready_not_hasRed (S := S) (env := env) (ready_of_ctx_val hC hv) ⟨_, _, hl⟩
  | step_rred C f' a k' env' m' t' a' m'' hr hC =>
      simp only [CState.ExprState.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact ready_not_hasRed (S := S) (env := env) (ready_of_ctx_val hC hv) (Or.inl ⟨_, _, _, hr⟩)
  | step_call C f' a k' env' m' fd args ty hc hC =>
      simp only [CState.ExprState.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact ready_not_hasRed (S := S) (env := env) (ready_of_ctx_val hC hv) (Or.inr ⟨_, _, _, hc⟩)
  | step_stuck C f' a k' env' m' K hC hns =>
      simp only [CState.ExprState.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact hns (ready_immSafe (ready_of_ctx_val hC hv))

/-! ## Shape of strategy transitions -/

/-- The conclusion of `ConfluentReflection.Hyps.t_shape`. -/
def Shape (S : ExtSpec) (ge : CGenv) (q : CState) (t : Trace) (q' : CState) : Prop :=
  ∃ v w, PS S ge q v ∧ CompCert.Step S ge v t w ∧ PS S ge w q' ∧
    ∀ t₁ u₁, CompCert.Step S ge v t₁ u₁ → ¬ PStep S ge v u₁ →
      ∃ q'', Cstrategy.Step S ge q t₁ q'' ∧ PS S ge u₁ q''

end CsemStrategyShape
end SafeCompCert
