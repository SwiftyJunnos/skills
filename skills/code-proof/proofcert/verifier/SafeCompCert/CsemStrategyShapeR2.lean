/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemPositionsR2
import SafeCompCert.CsemStrategyShape
import SafeCompCert.InertDebtCont
import SafeCompCert.RuntimeInvariantR2

/-!
# Shape of Cstrategy transitions in Csem under the R2 discipline (U7b)

R2 generalisation of `CsemStrategyShape`.  Under `UnorderedR2.NoUnseqR2` an
unordered node may hold one effectful operand next to *inert* siblings, so a
pure Csem step (reducing an inert sibling) and the impure step (the call or
builtin) can both be enabled in the same state.  The old proof closed the
mirror clause of `Shape` by the vacuous `CsemConfluence.mixed`; this is false
under R2 and is replaced by the *mirror at self*:

* `mirror_at_self`: every impure Csem transition from an expression state
  satisfying `NoUnseqR2 B` (any `B`) and `NonvolatileExpr` is a Cstrategy
  transition with the same trace and target.  The context of the effectful
  redex is a Cstrategy `Leftcontext` (`CsemPositionsR2.leftcontext_of_R2`):
  Cstrategy's left contexts only require left siblings to be `Simple`, and
  inert siblings are.
* `impure_at2`: an impure Csem transition from a state whose focus is an
  enabled non-effect-free redex resolves that very redex
  (`CsemPositionsR2.effect_unique2`).
* `mirror_debt_call` / `mirror_debt_builtin`: the same after Csem has first
  reduced `j` inert siblings; the strategy's outcome is `InertDebt.Ahead j` of
  Csem's.
* `t_shape2_of`: every Cstrategy transition from `q` has the `Shape` of
  `ConfluentReflection.Hyps.t_shape`, assuming only that the states reached
  from `q` by pure steps have an R2, non-volatile focus (`FocusOK ge`);
  `t_shape2` discharges this from `RuntimeInvariantR2.StateInvariant2` for
  verifier-accepted programs.
-/

namespace SafeCompCert
namespace CsemStrategyShapeR2

open CompCert
open CompCert.Smallstep
open VerifierWF
open UnorderedR2
open VerifierWFProofs
open CsemPureStep
open CsemPositions
open CsemConfluence
open CsemStrategyShape
open CsemPositionsR2 (leftcontext_of_R2 effect_unique2)
open InertDebt (IStepN Ahead)

variable {S : ExtSpec} {ge : CGenv} {B : BoundPred}

/-! ## The mirror at self -/

/-- Csem's argument casting on already-evaluated arguments is Cstrategy's
simple evaluation of the argument list. -/
theorem castArguments_evalSimpleList {e : CEnv} {m : Mem} {el : Exprlist}
    {tys : List CType} {vs : List Val} (h : CastArguments m el tys vs) :
    Cstrategy.EvalSimpleList ge e m el tys vs := by
  induction h with
  | cast_args_nil => exact .esrl_nil
  | cast_args_cons v ty el targ targs v1 vl hc _ ih =>
      exact .esrl_cons _ _ _ _ _ _ _ (.esr_val v ty) hc ih

/-- **`mirror_at_self`.**  Every impure Csem transition from an expression
state satisfying `NoUnseqR2 B` (any `B`) and `NonvolatileExpr` is a Cstrategy
transition with the same trace and the same target. -/
theorem mirror_at_self {f : Function} {E : Expr} {k : Cont} {env : CEnv} {m : Mem}
    {t : Trace} {u : CState}
    (hgood : NoUnseqR2 B E) (hnv : NonvolatileExpr E)
    (h : CompCert.Step S ge (.ExprState f E k env m) t u)
    (hnp : ¬ PStep S ge (.ExprState f E k env m) u) :
    Cstrategy.Step S ge (.ExprState f E k env m) t u := by
  rcases h with h | h
  · generalize hs : CState.ExprState f E k env m = s at h hnp
    cases h with
    | step_lred C' f' a' k' env' m' a'' m'' hl hC' =>
        exact absurd (.red C' f' a' k' env' m' a'' m'' .LV hC' (.lred hl)) hnp
    | step_rred C' f' a' k' env' m' t' a'' m'' hr hC' =>
        simp only [CState.ExprState.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        by_cases hb : IsBuiltin a'
        · have hlc := leftcontext_of_R2 hgood (builtin_not_effectFree hb) hC'
          cases hr with
          | red_builtin _ _ _ _ _ _ _ _ _ hcast hcall =>
              exact .inl (.step_builtin _ _ _ _ _ _ _ _ _ _ _ _ _
                hlc (castArguments_evalSimpleList hcast) hcall)
          | _ => simp [IsBuiltin] at hb
        · obtain rfl := rred_silent (NonvolatileCsem.nonvolatile_of_context hC' a' hnv) hb hr
          exact absurd (.red C' f a' k env m a'' m'' .RV hC' (.rred hr hb)) hnp
    | step_call C' f' a' k' env' m' fd args ty hc hC' =>
        simp only [CState.ExprState.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        have hlc := leftcontext_of_R2 hgood
          (fun hf => PureCsem.effectFree_not_callred hf hc) hC'
        cases hc with
        | red_call vf tyf _ _ _ _ _ _ _ _ hfind hcast htype hclass =>
            exact .inl (.step_call _ _ _ _ _ _ _ _ _ _ _ _ _ _
              hlc hclass (.esr_val vf tyf) (castArguments_evalSimpleList hcast)
              hfind htype)
    | step_stuck C' f' a' k' env' m' K hC' hns =>
        exact absurd (.stuck C' f' a' k' env' m' K hC' hns) hnp
  · exact .inr h

/-- The expression of an expression state obeys the R2 discipline w.r.t. the
runtime binding of its own environment, and is non-volatile.  This is the
part of `RuntimeInvariantR2.StateInvariant2 ge` used by the shape proof
(`focusOK_of_stateInvariant2`). -/
def FocusOK (ge : CGenv) : CState → Prop
  | .ExprState _ E _ e _ => NoUnseqR2 (BoundE ge e) E ∧ NonvolatileExpr E
  | _ => True

theorem focusOK_of_stateInvariant2 {s : CState}
    (h : RuntimeInvariantR2.StateInvariant2 ge s) : FocusOK ge s := by
  cases s with
  | ExprState f E k e m => exact ⟨h.ordering.2.1, h.nonvolatile.2.1⟩
  | _ => trivial

/-- `mirror_at_self` for an arbitrary state. -/
theorem mirror_at_self_state {q u : CState} {t : Trace} (hq : FocusOK ge q)
    (h : CompCert.Step S ge q t u) (hnp : ¬ PStep S ge q u) :
    Cstrategy.Step S ge q t u := by
  cases q with
  | ExprState f E k env m => exact mirror_at_self hq.1 hq.2 h hnp
  | _ =>
      rcases h with h | h
      · cases h
      · exact .inr h

/-- The mirror clause of `CsemStrategyShape.Shape` at `v = q`, `q'' = u₁`. -/
theorem shape_mirror_self {q : CState} (hq : FocusOK ge q) :
    ∀ t₁ u₁, CompCert.Step S ge q t₁ u₁ → ¬ PStep S ge q u₁ →
      ∃ q'', Cstrategy.Step S ge q t₁ q'' ∧ PS S ge u₁ q'' :=
  fun _ _ h hn => ⟨_, mirror_at_self_state hq h hn, .refl _⟩

/-! ## Effect uniqueness for impure transitions -/

/-- **`impure_at2`**: R2 version of `CsemStrategyShape.impure_at`.  An impure
Csem transition from a state whose focus `a` is an enabled non-effect-free
redex resolves that very redex. -/
theorem impure_at2 {f : Function} {C : Expr → Expr} {a : Expr} {k : Cont}
    {env : CEnv} {m : Mem} {t : Trace} {u : CState}
    (hgood : NoUnseqR2 B (C a)) (hnv : NonvolatileExpr (C a))
    (hC : Context .RV .RV C) (hred : HasRed S ge env m .RV a)
    (heff : ¬ EffectFree a)
    (h : CompCert.Step S ge (.ExprState f (C a) k env m) t u)
    (hnp : ¬ PStep S ge (.ExprState f (C a) k env m) u) :
    (∃ a' m', Rred S ge a m t a' m' ∧ u = .ExprState f (C a') k env m') ∨
      (∃ fd args ty, Callred ge a m fd args ty ∧ t = E0 ∧
        u = .Callstate fd args (.Kcall f env C ty k) m) := by
  rcases h with h | h
  · generalize hs : CState.ExprState f (C a) k env m = s at h hnp
    cases h with
    | step_lred C' f' a' k' env' m' a'' m'' hl hC' =>
        exact absurd (.red C' f' a' k' env' m' a'' m'' .LV hC' (.lred hl)) hnp
    | step_rred C' f' a' k' env' m' t' a'' m'' hr hC' =>
        simp only [CState.ExprState.injEq] at hs
        obtain ⟨rfl, heq, rfl, rfl, rfl⟩ := hs
        by_cases hb : IsBuiltin a'
        · rcases effect_unique2 hC hC' hgood hred heff heq.symm with
            ⟨-, rfl, hCC⟩ | ⟨-, hnot⟩ | ⟨hi, -⟩
          · exact Or.inl ⟨a'', m'', hr, by rw [hCC]⟩
          · exact absurd (Or.inl ⟨_, _, _, hr⟩) hnot
          · exact absurd (inertK_effectFree hi) (builtin_not_effectFree hb)
        · have hnva := NonvolatileCsem.nonvolatile_of_context hC' a'
            (by rw [← heq]; exact hnv)
          obtain rfl := rred_silent hnva hb hr
          exact absurd (.red C' f a' k env m a'' m'' .RV hC' (.rred hr hb)) hnp
    | step_call C' f' a' k' env' m' fd args ty hc hC' =>
        simp only [CState.ExprState.injEq] at hs
        obtain ⟨rfl, heq, rfl, rfl, rfl⟩ := hs
        rcases effect_unique2 hC hC' hgood hred heff heq.symm with
          ⟨-, rfl, hCC⟩ | ⟨-, hnot⟩ | ⟨hi, -⟩
        · have : C' = C := funext hCC
          subst this
          exact Or.inr ⟨fd, args, ty, hc, rfl, rfl⟩
        · exact absurd (Or.inr ⟨_, _, _, hc⟩) hnot
        · exact absurd hc
            (fun hc => PureCsem.effectFree_not_callred (inertK_effectFree hi) hc)
    | step_stuck C' f' a' k' env' m' K hC' hns =>
        exact absurd (.stuck C' f' a' k' env' m' K hC' hns) hnp
  · exact absurd hred (ready_not_hasRed (ready_of_ctx_val hC (sstep_exprState_val h)))

theorem pstep_not_callstate {s : CState} {fd : CFundefC} {vs : List Val} {k : Cont}
    {m : Mem} : ¬ PStep S ge s (.Callstate fd vs k m) := by
  intro hp
  generalize hy : CState.Callstate fd vs k m = s' at hp
  cases hp <;> cases hy

/-! ## The mirror with debt (Csem reduced inert siblings first) -/

/-- **Mirror with debt, call case.**  `v = ExprState f (C h) k e m` has an
enabled call `h` at `C`; Csem first performs `j` inert steps (reaching `x`)
and then an impure step to `u`.  That impure step is the same call,
Cstrategy performs the call from `v` itself, and its outcome is `Ahead j` of
`u` (the inert debt now sits in the `Kcall` frame). -/
theorem mirror_debt_call {f : Function} {C : Expr → Expr} {h x : Expr} {k : Cont}
    {e : CEnv} {m : Mem} {fd : CFundefC} {vs : List Val} {ty : CType} {j : Nat}
    {t : Trace} {u : CState} {B' : BoundPred}
    (hC : Context .RV .RV C) (hc : Callred ge h m fd vs ty)
    (hgv : NoUnseqR2 B (C h)) (hnvv : NonvolatileExpr (C h))
    (hi : IStepN ge e j (C h) x)
    (hgx : NoUnseqR2 B' x) (hnvx : NonvolatileExpr x)
    (hstep : CompCert.Step S ge (.ExprState f x k e m) t u)
    (hnp : ¬ PStep S ge (.ExprState f x k e m) u) :
    t = E0 ∧
      Cstrategy.Step S ge (.ExprState f (C h) k e m) E0
        (.Callstate fd vs (.Kcall f e C ty k) m) ∧
      Ahead ge j (.Callstate fd vs (.Kcall f e C ty k) m) u := by
  obtain ⟨C', hC', rfl, hsteps⟩ :=
    InertDebt.istepN_split hC (InertDebt.frozen_of_callred (e := e) hc) hi
  have hnef : ¬ EffectFree h := fun hf => PureCsem.effectFree_not_callred hf hc
  have hcs : Cstrategy.Step S ge (.ExprState f (C h) k e m) E0
      (.Callstate fd vs (.Kcall f e C ty k) m) :=
    mirror_at_self hgv hnvv (.inl (.step_call C f h k e m fd vs ty hc hC))
      pstep_not_callstate
  rcases impure_at2 hgx hnvx hC' (Or.inr ⟨_, _, _, hc⟩) hnef hstep hnp with
    ⟨_, _, hr, -⟩ | ⟨fd', vs', ty', hc', rfl, rfl⟩
  · cases hc; cases hr
  · obtain ⟨rfl, rfl, rfl⟩ := LocalConfluence.callred_deterministic hc hc'
    refine ⟨rfl, hcs, ?_⟩
    have := InertDebt.StateRel.call (Rx := fun e n x y => IStepN ge e n x y) (fd := fd)
      (vs := vs) (m := m)
      (InertDebt.ContRel.kcall (f := f) (ty := ty) (fun v => hsteps (.Eval v ty))
        (InertDebt.ContRel.refl (R := fun e n x y => IStepN ge e n x y)
          (fun _ a => IStepN.zero a) k))
    rw [Nat.add_zero] at this
    exact this

/-- **Mirror with debt, builtin case.**  `v = ExprState f (C h) k e m` has an
enabled builtin `h` at `C`; Csem first performs `j` inert steps (reaching `x`)
and then an impure step to `u`.  That step is the builtin, Cstrategy performs
the builtin from `v` with the same trace, and the outcome is `Ahead j` of `u`.
Inert steps do not touch memory, so the external call sees the same memory. -/
theorem mirror_debt_builtin {f : Function} {C : Expr → Expr} {h h₀ x : Expr} {k : Cont}
    {e : CEnv} {m m₀ : Mem} {t₀ : Trace} {j : Nat}
    {t : Trace} {u : CState} {B' : BoundPred}
    (hC : Context .RV .RV C) (hb : IsBuiltin h) (hrr : Rred S ge h m t₀ h₀ m₀)
    (hgv : NoUnseqR2 B (C h))
    (hi : IStepN ge e j (C h) x)
    (hgx : NoUnseqR2 B' x) (hnvx : NonvolatileExpr x)
    (hstep : CompCert.Step S ge (.ExprState f x k e m) t u)
    (hnp : ¬ PStep S ge (.ExprState f x k e m) u) :
    ∃ a' m', Cstrategy.Step S ge (.ExprState f (C h) k e m) t (.ExprState f (C a') k e m') ∧
      Ahead ge j (.ExprState f (C a') k e m') u := by
  obtain ⟨C', hC', rfl, hsteps⟩ :=
    InertDebt.istepN_split hC (InertDebt.frozen_of_builtin (e := e) hb hrr) hi
  have hnef : ¬ EffectFree h := builtin_not_effectFree hb
  have hlc := leftcontext_of_R2 hgv hnef hC
  rcases impure_at2 hgx hnvx hC' (Or.inl ⟨_, _, _, hrr⟩) hnef hstep hnp with
    ⟨a', m', hr, rfl⟩ | ⟨_, _, _, hc, -⟩
  · refine ⟨a', m', ?_, ?_⟩
    · cases hr with
      | red_builtin _ _ _ _ _ _ _ _ _ hcast hcall =>
          exact .inl (.step_builtin _ _ _ _ _ _ _ _ _ _ _ _ _
            hlc (castArguments_evalSimpleList hcast) hcall)
      | _ => simp [IsBuiltin] at hb
    · have := InertDebt.StateRel.expr (Rx := fun e n x y => IStepN ge e n x y) (f := f)
        (m := m') (hsteps a')
        (InertDebt.ContRel.refl (R := fun e n x y => IStepN ge e n x y)
          (fun _ a => IStepN.zero a) k)
      rw [Nat.add_zero] at this
      exact this
  · cases hc; simp [IsBuiltin] at hb

/-! ## Shape of strategy transitions

The runtime invariant enters only through `FocusOK ge` at the states reached
from the strategy state by pure Csem steps (`hfocus`). -/

theorem nonvolatile_focus2 {f : Function} {C : Expr → Expr} {a : Expr} {k : Cont}
    {env : CEnv} {m : Mem} (hq : FocusOK ge (.ExprState f (C a) k env m))
    {K : Kind} (hC : Context K .RV C) : NonvolatileExpr a :=
  NonvolatileCsem.nonvolatile_of_context hC a hq.2

/-- `shape_pure` under R2: Csem may have an impure step from `q` while some
pure step is also enabled (an inert sibling of an enabled call), so the old
vacuous mirror (`CsemConfluence.mixed`) is replaced by `shape_mirror_self`. -/
theorem shape_pure2 {q x y q' : CState} (hq : FocusOK ge q)
    (h1 : PS S ge q x) (h2 : PStep S ge x y) (h3 : PS S ge y q') :
    Shape S ge q E0 q' := by
  obtain ⟨w, hw, hwq⟩ : ∃ w, PStep S ge q w ∧ PS S ge w q' := by
    cases h1 with
    | refl => exact ⟨y, h2, h3⟩
    | step hp hrest => exact ⟨_, hp, ps_trans hrest (.step h2 h3)⟩
  exact ⟨q, w, .refl _, pstep_step hw, hwq, shape_mirror_self hq⟩

theorem shape_pure_ne2 {q q' : CState} (hq : FocusOK ge q)
    (h : PS S ge q q') (hne : q ≠ q') : Shape S ge q E0 q' := by
  cases h with
  | refl => exact absurd rfl hne
  | step hp hrest => exact shape_pure2 hq (.refl _) hp hrest

theorem shape_call2 {f : Function} {C : Expr → Expr} {rf : Expr} {rargs : Exprlist}
    {ty : CType} {k : Cont} {e : CEnv} {m : Mem} {targs : List CType} {tres : CType}
    {cc : CallingConvention} {vf : Val} {vargs : List Val} {fd : CFundefC}
    (hfocus : ∀ v, PS S ge (.ExprState f (C (.Ecall rf rargs ty)) k e m) v →
      v ≠ .Stuckstate → FocusOK ge v)
    (hleft : Cstrategy.Leftcontext .RV .RV C) (hclass : classifyFun rf.typeof = .f targs tres cc)
    (hrf : Cstrategy.EvalSimpleRvalue ge e m rf vf)
    (hargs : Cstrategy.EvalSimpleList ge e m rargs targs vargs)
    (hfind : Genv.findFunct ge.genvGenv vf = some fd)
    (htype : typeOfFundef fd = .Tfunction targs tres cc) :
    Shape S ge (.ExprState f (C (.Ecall rf rargs ty)) k e m) E0
      (.Callstate fd vargs (.Kcall f e C ty k) m) := by
  have hC := hleft.toContext
  have hs1 := EvalSimpleRvalue.psteps (S := S) (f := f) (k := k) hrf
    (fun x => C (.Ecall x rargs ty))
    (Cstrategy.Context.compose hC (.ctx_call_left .RV (fun x => x) rargs ty (.ctx_top .RV)))
  obtain ⟨raw, hcast, hs2⟩ := EvalSimpleList.psteps (S := S) (f := f) (k := k)
    hargs (fun args => C (.Ecall (.Eval vf rf.typeof) args ty))
    (.call (.Eval vf rf.typeof) .Enil ty C hC)
  have hcall : Callred ge
      (.Ecall (.Eval vf rf.typeof) (Cstrategy.RvalList raw rargs) ty) m fd vargs ty :=
    .red_call vf rf.typeof m targs tres cc (Cstrategy.RvalList raw rargs) ty fd vargs
      hfind hcast htype hclass
  have hsv := ps_trans hs1 hs2
  refine ⟨_, _, hsv, .inl (.step_call C f _ k e m fd vargs ty hcall hC), .refl _, ?_⟩
  intro t₁ u₁ h1 hn
  have hv := hfocus _ hsv (by simp)
  rcases impure_at2 (C := C) hv.1 hv.2 hC (Or.inr ⟨_, _, _, hcall⟩)
      (fun hf => PureCsem.effectFree_not_callred hf hcall) h1 hn with
    ⟨_, _, hr, -⟩ | ⟨fd', args', ty', hc', rfl, rfl⟩
  · cases hr
  · obtain ⟨rfl, rfl, rfl⟩ := LocalConfluence.callred_deterministic hcall hc'
    exact ⟨_, .inl (.step_call f C rf rargs ty k e m targs tres cc vf vargs fd
      hleft hclass hrf hargs hfind htype), .refl _⟩

theorem shape_builtin2 {f : Function} {C : Expr → Expr} {ef : ExternalFunction}
    {tyargs : List CType} {rargs : Exprlist} {ty : CType} {k : Cont} {e : CEnv} {m : Mem}
    {vargs : List Val} {t : Trace} {vres : Val} {m' : Mem}
    (hfocus : ∀ v, PS S ge (.ExprState f (C (.Ebuiltin ef tyargs rargs ty)) k e m) v →
      v ≠ .Stuckstate → FocusOK ge v)
    (hleft : Cstrategy.Leftcontext .RV .RV C)
    (hargs : Cstrategy.EvalSimpleList ge e m rargs tyargs vargs)
    (hcall : externalCall S ef ge vargs m t vres m') :
    Shape S ge (.ExprState f (C (.Ebuiltin ef tyargs rargs ty)) k e m) t
      (.ExprState f (C (.Eval vres ty)) k e m') := by
  have hC := hleft.toContext
  obtain ⟨raw, hcast, hs⟩ := EvalSimpleList.psteps (S := S) (f := f) (k := k)
    hargs (fun args => C (.Ebuiltin ef tyargs args ty)) (.builtin ef tyargs .Enil ty C hC)
  have hr : Rred S ge (.Ebuiltin ef tyargs (Cstrategy.RvalList raw rargs) ty) m t
      (.Eval vres ty) m' :=
    .red_builtin ef tyargs _ ty m vargs t vres m' hcast hcall
  refine ⟨_, _, hs, .inl (.step_rred C f _ k e m t _ m' hr hC), .refl _, ?_⟩
  intro t₁ u₁ h1 hn
  have hv := hfocus _ hs (by simp)
  rcases impure_at2 (C := C) hv.1 hv.2 hC (Or.inl ⟨_, _, _, hr⟩)
      (builtin_not_effectFree (by simp [IsBuiltin])) h1 hn with
    ⟨a', m'', hr', rfl⟩ | ⟨_, _, _, hc, -⟩
  · cases hr' with
    | red_builtin _ _ _ _ _ vargs' _ vres' _ hcast' hcall' =>
        obtain rfl := castArguments_det hcast hcast'
        exact ⟨_, .inl (.step_builtin f C ef tyargs rargs ty k e m vargs t₁ vres' m''
          hleft hargs hcall'), .refl _⟩
  · cases hc

/-- **`t_shape2_of`.**  Every Cstrategy transition from `q` has the shape
`P* · h · P*` in Csem, with the mirror property, provided the states reached
from `q` by pure Csem steps have an R2, non-volatile focus. -/
theorem t_shape2_of {q q' : CState} {t : Trace}
    (hfocus : ∀ v, PS S ge q v → v ≠ .Stuckstate → FocusOK ge v)
    (h : Cstrategy.Step S ge q t q') :
    Shape S ge q t q' := by
  rcases h with h | h
  · cases h with
    | step_expr f r k e m v ty heval hnot hty =>
        subst ty
        have hs := EvalSimpleRvalue.psteps (S := S) (f := f) (k := k) heval
          (fun x => x) (.ctx_top .RV)
        exact shape_pure_ne2 (hfocus _ (.refl _) (by simp)) hs (by intro heq; cases r <;> simp_all)
    | step_rvalof_volatile f C l ty k e m b ofs bf t v hleft hl hderef hty hvol =>
        have hnv := nonvolatile_focus2 (hfocus _ (.refl _) (by simp)) hleft.toContext
        simp only [NonvolatileExpr] at hnv
        rw [NonvolatileCsem.typeIsVolatile_false_of_typeNonvolatile hnv.2] at hvol
        cases hvol
    | step_seqand_true f C r1 r2 ty k e m v hleft heval hbool =>
        have hC := hleft.toContext
        exact shape_pure2 (hfocus _ (.refl _) (by simp))
          (EvalSimpleRvalue.psteps heval (fun x => C (.Eseqand x r2 ty))
            (Cstrategy.Context.compose hC
              (.ctx_seqand .RV (fun x => x) r2 ty (.ctx_top .RV))))
          (pstep_rred (.red_seqand_true v r1.typeof r2 ty m hbool)
            (by simp [IsBuiltin]) hC) (.refl _)
    | step_seqand_false f C r1 r2 ty k e m v hleft heval hbool =>
        have hC := hleft.toContext
        exact shape_pure2 (hfocus _ (.refl _) (by simp))
          (EvalSimpleRvalue.psteps heval (fun x => C (.Eseqand x r2 ty))
            (Cstrategy.Context.compose hC
              (.ctx_seqand .RV (fun x => x) r2 ty (.ctx_top .RV))))
          (pstep_rred (.red_seqand_false v r1.typeof r2 ty m hbool)
            (by simp [IsBuiltin]) hC) (.refl _)
    | step_seqor_true f C r1 r2 ty k e m v hleft heval hbool =>
        have hC := hleft.toContext
        exact shape_pure2 (hfocus _ (.refl _) (by simp))
          (EvalSimpleRvalue.psteps heval (fun x => C (.Eseqor x r2 ty))
            (Cstrategy.Context.compose hC
              (.ctx_seqor .RV (fun x => x) r2 ty (.ctx_top .RV))))
          (pstep_rred (.red_seqor_true v r1.typeof r2 ty m hbool)
            (by simp [IsBuiltin]) hC) (.refl _)
    | step_seqor_false f C r1 r2 ty k e m v hleft heval hbool =>
        have hC := hleft.toContext
        exact shape_pure2 (hfocus _ (.refl _) (by simp))
          (EvalSimpleRvalue.psteps heval (fun x => C (.Eseqor x r2 ty))
            (Cstrategy.Context.compose hC
              (.ctx_seqor .RV (fun x => x) r2 ty (.ctx_top .RV))))
          (pstep_rred (.red_seqor_false v r1.typeof r2 ty m hbool)
            (by simp [IsBuiltin]) hC) (.refl _)
    | step_condition f C r1 r2 r3 ty k e m v b hleft heval hbool =>
        have hC := hleft.toContext
        exact shape_pure2 (hfocus _ (.refl _) (by simp))
          (EvalSimpleRvalue.psteps heval (fun x => C (.Econdition x r2 r3 ty))
            (Cstrategy.Context.compose hC
              (.ctx_condition .RV (fun x => x) r2 r3 ty (.ctx_top .RV))))
          (pstep_rred (.red_condition v r1.typeof r2 r3 ty b m hbool)
            (by simp [IsBuiltin]) hC) (.refl _)
    | step_assign f C l r ty k e m b ofs bf v v1 t m' v' hleft hl hr hcast hstore hty =>
        subst ty
        have hC := hleft.toContext
        have hnv := nonvolatile_focus2 (hfocus _ (.refl _) (by simp)) hC
        simp only [NonvolatileExpr] at hnv
        obtain rfl := assignLoc_silent
          (NonvolatileCsem.typeIsVolatile_false_of_typeNonvolatile hnv.2.2) hstore
        have hs1 := EvalSimpleLvalue.psteps (S := S) (f := f) (k := k) hl
          (fun x => C (.Eassign x r l.typeof))
          (Cstrategy.Context.compose hC
            (.ctx_assign_left .LV (fun x => x) r l.typeof (.ctx_top .LV)))
        have hs2 := EvalSimpleRvalue.psteps (S := S) (f := f) (k := k) hr
          (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof))
          (Cstrategy.Context.compose hC
            (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
              (.ctx_top .RV)))
        exact shape_pure2 (hfocus _ (.refl _) (by simp)) (ps_trans hs1 hs2)
          (pstep_rred (.red_assign b ofs l.typeof bf v r.typeof m v1 E0 m' v' hcast hstore)
            (by simp [IsBuiltin]) hC) (.refl _)
    | step_assignop f C op l r tyres ty k e m b ofs bf v1 v2 v3 v4 t1 t2 m' v' t
        hleft hl hderef hr hbin hcast hstore hty ht =>
        subst ty t
        have hC := hleft.toContext
        have hnv := nonvolatile_focus2 (hfocus _ (.refl _) (by simp)) hC
        simp only [NonvolatileExpr] at hnv
        have hvol := NonvolatileCsem.typeIsVolatile_false_of_typeNonvolatile hnv.2.2.2
        obtain rfl := PureCsem.derefLoc_nonvolatile_silent hvol hderef
        obtain rfl := assignLoc_silent hvol hstore
        have hs1 := EvalSimpleLvalue.psteps (S := S) (f := f) (k := k) hl
          (fun x => C (.Eassignop op x r tyres l.typeof))
          (Cstrategy.Context.compose hC
            (.ctx_assignop_left .LV (fun x => x) op r tyres l.typeof (.ctx_top .LV)))
        have hs2 := EvalSimpleRvalue.psteps (S := S) (f := f) (k := k) hr
          (fun x => C (.Eassignop op (.Eloc b ofs bf l.typeof) x tyres l.typeof))
          (Cstrategy.Context.compose hC
            (.ctx_assignop_right .RV (fun x => x) op (.Eloc b ofs bf l.typeof)
              tyres l.typeof (.ctx_top .RV)))
        have h1 : PStep S ge
            (.ExprState f (C (.Eassignop op (.Eloc b ofs bf l.typeof)
              (.Eval v2 r.typeof) tyres l.typeof)) k e m)
            (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
              (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m) :=
          pstep_rred (.red_assignop op b ofs l.typeof bf v2 r.typeof tyres m E0 v1 hderef)
            (by simp [IsBuiltin]) hC
        have hbinC : Context .RV .RV
            (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)) :=
          Cstrategy.Context.compose hC
            (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
              (.ctx_top .RV))
        have h2 : PStep S ge
            (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
              (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m)
            (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
              (.Eval v3 tyres) l.typeof)) k e m) :=
          pstep_rred (C := fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof))
            (.red_binop op v1 l.typeof v2 r.typeof tyres m v3 hbin)
            (by simp [IsBuiltin]) hbinC
        have h3 : PStep S ge
            (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
              (.Eval v3 tyres) l.typeof)) k e m)
            (.ExprState f (C (.Eval v' l.typeof)) k e m') :=
          pstep_rred (.red_assign b ofs l.typeof bf v3 tyres m v4 E0 m' v' hcast hstore)
            (by simp [IsBuiltin]) hC
        exact shape_pure2 (hfocus _ (.refl _) (by simp)) (ps_trans hs1 hs2) h1 (.step h2 (ps_one h3))
    | step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1 v2 t
        hleft hl hderef hr hfail hty =>
        subst ty
        have hC := hleft.toContext
        have hnv := nonvolatile_focus2 (hfocus _ (.refl _) (by simp)) hC
        simp only [NonvolatileExpr] at hnv
        have hvol := NonvolatileCsem.typeIsVolatile_false_of_typeNonvolatile hnv.2.2.2
        obtain rfl := PureCsem.derefLoc_nonvolatile_silent hvol hderef
        have hs1 := EvalSimpleLvalue.psteps (S := S) (f := f) (k := k) hl
          (fun x => C (.Eassignop op x r tyres l.typeof))
          (Cstrategy.Context.compose hC
            (.ctx_assignop_left .LV (fun x => x) op r tyres l.typeof (.ctx_top .LV)))
        have hs2 := EvalSimpleRvalue.psteps (S := S) (f := f) (k := k) hr
          (fun x => C (.Eassignop op (.Eloc b ofs bf l.typeof) x tyres l.typeof))
          (Cstrategy.Context.compose hC
            (.ctx_assignop_right .RV (fun x => x) op (.Eloc b ofs bf l.typeof)
              tyres l.typeof (.ctx_top .RV)))
        have h1 : PStep S ge
            (.ExprState f (C (.Eassignop op (.Eloc b ofs bf l.typeof)
              (.Eval v2 r.typeof) tyres l.typeof)) k e m)
            (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
              (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m) :=
          pstep_rred (.red_assignop op b ofs l.typeof bf v2 r.typeof tyres m E0 v1 hderef)
            (by simp [IsBuiltin]) hC
        have hbinC : Context .RV .RV
            (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)) :=
          Cstrategy.Context.compose hC
            (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
              (.ctx_top .RV))
        refine shape_pure2 (hfocus _ (.refl _) (by simp)) (ps_trans hs1 hs2) h1 ?_
        cases hbin : semBinaryOperation ge.genvCenv op v1 l.typeof v2 r.typeof m with
        | none =>
            have hnot : ¬ ImmSafe S ge e .RV
                (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) m := by
              intro hsafe
              obtain ⟨v, hv⟩ := CstrategyStuckProof.immSafe_binop hsafe
              rw [hbin] at hv
              contradiction
            exact ps_one (.stuck
              (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof))
              f _ k e m .RV hbinC hnot)
        | some v3 =>
            have h2 : PStep S ge
                (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
                  (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m)
                (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
                  (.Eval v3 tyres) l.typeof)) k e m) :=
              pstep_rred (C := fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof))
                (.red_binop op v1 l.typeof v2 r.typeof tyres m v3 hbin)
                (by simp [IsBuiltin]) hbinC
            refine .step h2 (ps_one (.stuck C f _ k e m .RV hC ?_))
            intro hsafe
            obtain ⟨v, m', v', t', _, hv, ha⟩ := CstrategyStuckProof.immSafe_assign hsafe
            cases hcast : semCast v3 tyres l.typeof m with
            | none => rw [hcast] at hv; contradiction
            | some v4 =>
                have hbad : ∀ t2 m' v', ¬ AssignLoc ge l.typeof m b ofs bf v4 t2 m' v' := by
                  simpa [hbin, hcast] using hfail
                rw [hcast] at hv
                cases hv
                exact hbad t' m' v' ha
    | step_postincr f C id l ty k e m b ofs bf v1 v2 v3 t1 t2 m' v' t
        hleft hl hderef hincr hcast hstore hty ht =>
        subst ty t
        have hC := hleft.toContext
        have hnv := nonvolatile_focus2 (hfocus _ (.refl _) (by simp)) hC
        simp only [NonvolatileExpr] at hnv
        have hvol := NonvolatileCsem.typeIsVolatile_false_of_typeNonvolatile hnv.2
        obtain rfl := PureCsem.derefLoc_nonvolatile_silent hvol hderef
        obtain rfl := assignLoc_silent hvol hstore
        have hs := EvalSimpleLvalue.psteps (S := S) (f := f) (k := k) hl
          (fun x => C (.Epostincr id x l.typeof))
          (Cstrategy.Context.compose hC
            (.ctx_postincr .LV (fun x => x) id l.typeof (.ctx_top .LV)))
        let op : BinaryOperation := match id with | .Incr => .Oadd | .Decr => .Osub
        have h1 : PStep S ge
            (.ExprState f (C (.Epostincr id (.Eloc b ofs bf l.typeof) l.typeof)) k e m)
            (.ExprState f (C (.Ecomma
              (.Eassign (.Eloc b ofs bf l.typeof)
                (.Ebinop op (.Eval v1 l.typeof) (.Eval (.Vint 1) typeInt32s)
                  (incrdecrType l.typeof)) l.typeof)
              (.Eval v1 l.typeof) l.typeof)) k e m) :=
          pstep_rred (.red_postincr id b ofs l.typeof bf m E0 v1 op hderef
            (by cases id <;> rfl)) (by simp [IsBuiltin]) hC
        have hbin : semBinaryOperation ge.genvCenv op v1 l.typeof
            (.Vint 1) typeInt32s m = some v2 := by cases id <;> exact hincr
        have hbinC : Context .RV .RV (fun x => C (.Ecomma
            (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)
            (.Eval v1 l.typeof) l.typeof)) :=
          Cstrategy.Context.compose hC
            (.ctx_comma .RV _ (.Eval v1 l.typeof) l.typeof
              (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
                (.ctx_top .RV)))
        have h2 := pstep_rred (S := S) (f := f) (k := k) (e := e)
          (.red_binop op v1 l.typeof (.Vint 1) typeInt32s (incrdecrType l.typeof) m v2 hbin)
          (by simp [IsBuiltin]) hbinC
        have hassignC : Context .RV .RV
            (fun x => C (.Ecomma x (.Eval v1 l.typeof) l.typeof)) :=
          Cstrategy.Context.compose hC
            (.ctx_comma .RV (fun x => x) (.Eval v1 l.typeof) l.typeof (.ctx_top .RV))
        have h3 := pstep_rred (S := S) (f := f) (k := k) (e := e)
          (.red_assign b ofs l.typeof bf v2 (incrdecrType l.typeof) m v3 E0 m' v'
            hcast hstore) (by simp [IsBuiltin]) hassignC
        have h4 : PStep S ge
            (.ExprState f (C (.Ecomma (.Eval v' l.typeof) (.Eval v1 l.typeof) l.typeof)) k e m')
            (.ExprState f (C (.Eval v1 l.typeof)) k e m') :=
          pstep_rred (.red_comma v' l.typeof (.Eval v1 l.typeof) l.typeof m' rfl)
            (by simp [IsBuiltin]) hC
        exact shape_pure2 (hfocus _ (.refl _) (by simp)) hs h1 (.step h2 (.step h3 (ps_one h4)))
    | step_postincr_stuck f C id l ty k e m b ofs bf v1 t hleft hl hderef hfail hty =>
        subst ty
        have hC := hleft.toContext
        have hnv := nonvolatile_focus2 (hfocus _ (.refl _) (by simp)) hC
        simp only [NonvolatileExpr] at hnv
        have hvol := NonvolatileCsem.typeIsVolatile_false_of_typeNonvolatile hnv.2
        obtain rfl := PureCsem.derefLoc_nonvolatile_silent hvol hderef
        have hs := EvalSimpleLvalue.psteps (S := S) (f := f) (k := k) hl
          (fun x => C (.Epostincr id x l.typeof))
          (Cstrategy.Context.compose hC
            (.ctx_postincr .LV (fun x => x) id l.typeof (.ctx_top .LV)))
        let op : BinaryOperation := match id with | .Incr => .Oadd | .Decr => .Osub
        have h1 : PStep S ge
            (.ExprState f (C (.Epostincr id (.Eloc b ofs bf l.typeof) l.typeof)) k e m)
            (.ExprState f (C (.Ecomma
              (.Eassign (.Eloc b ofs bf l.typeof)
                (.Ebinop op (.Eval v1 l.typeof) (.Eval (.Vint 1) typeInt32s)
                  (incrdecrType l.typeof)) l.typeof)
              (.Eval v1 l.typeof) l.typeof)) k e m) :=
          pstep_rred (.red_postincr id b ofs l.typeof bf m E0 v1 op hderef
            (by cases id <;> rfl)) (by simp [IsBuiltin]) hC
        have hbinC : Context .RV .RV (fun x => C (.Ecomma
            (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)
            (.Eval v1 l.typeof) l.typeof)) :=
          Cstrategy.Context.compose hC
            (.ctx_comma .RV _ (.Eval v1 l.typeof) l.typeof
              (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
                (.ctx_top .RV)))
        have hassignC : Context .RV .RV
            (fun x => C (.Ecomma x (.Eval v1 l.typeof) l.typeof)) :=
          Cstrategy.Context.compose hC
            (.ctx_comma .RV (fun x => x) (.Eval v1 l.typeof) l.typeof (.ctx_top .RV))
        refine shape_pure2 (hfocus _ (.refl _) (by simp)) hs h1 ?_
        cases hincr : semIncrdecr ge.genvCenv id v1 l.typeof m with
        | none =>
            have hbin : semBinaryOperation ge.genvCenv op v1 l.typeof
                (.Vint 1) typeInt32s m = none := by
              cases id <;> exact hincr
            have hnot : ¬ ImmSafe S ge e .RV
                (.Ebinop op (.Eval v1 l.typeof) (.Eval (.Vint 1) typeInt32s)
                  (incrdecrType l.typeof)) m := by
              intro hsafe
              obtain ⟨v, hv⟩ := CstrategyStuckProof.immSafe_binop hsafe
              rw [hbin] at hv
              contradiction
            exact ps_one (.stuck (fun x => C (.Ecomma
              (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)
              (.Eval v1 l.typeof) l.typeof)) f _ k e m .RV hbinC hnot)
        | some v2 =>
            have hbin : semBinaryOperation ge.genvCenv op v1 l.typeof
                (.Vint 1) typeInt32s m = some v2 := by
              cases id <;> exact hincr
            have h2 := pstep_rred (S := S) (f := f) (k := k) (e := e)
              (.red_binop op v1 l.typeof (.Vint 1) typeInt32s (incrdecrType l.typeof) m v2 hbin)
              (by simp [IsBuiltin]) hbinC
            refine .step h2 (ps_one (.stuck (fun x => C (.Ecomma x (.Eval v1 l.typeof) l.typeof))
              f _ k e m .RV hassignC ?_))
            intro hsafe
            obtain ⟨v, m', v', t', _, hv, ha⟩ := CstrategyStuckProof.immSafe_assign hsafe
            cases hcast : semCast v2 (incrdecrType l.typeof) l.typeof m with
            | none => rw [hcast] at hv; contradiction
            | some v3 =>
                have hbad : ∀ t2 m' v',
                    ¬ AssignLoc ge l.typeof m b ofs bf v3 t2 m' v' := by
                  simpa [hincr, hcast] using hfail
                rw [hcast] at hv
                cases hv
                exact hbad t' m' v' ha
    | step_comma f C r1 r2 ty k e m v hleft heval hty =>
        subst ty
        have hC := hleft.toContext
        exact shape_pure2 (hfocus _ (.refl _) (by simp))
          (EvalSimpleRvalue.psteps heval (fun x => C (.Ecomma x r2 r2.typeof))
            (Cstrategy.Context.compose hC
              (.ctx_comma .RV (fun x => x) r2 r2.typeof (.ctx_top .RV))))
          (pstep_rred (.red_comma v r1.typeof r2 r2.typeof m rfl)
            (by simp [IsBuiltin]) hC) (.refl _)
    | step_paren f C r tycast ty k e m v1 v hleft heval hcast =>
        have hC := hleft.toContext
        exact shape_pure2 (hfocus _ (.refl _) (by simp))
          (EvalSimpleRvalue.psteps heval (fun x => C (.Eparen x tycast ty))
            (Cstrategy.Context.compose hC
              (.ctx_paren .RV (fun x => x) tycast ty (.ctx_top .RV))))
          (pstep_rred (.red_paren v1 r.typeof tycast ty m v hcast)
            (by simp [IsBuiltin]) hC) (.refl _)
    | step_call f C rf rargs ty k e m targs tres cc vf vargs fd hleft hclass hrf hargs
        hfind htype =>
        exact shape_call2 hfocus hleft hclass hrf hargs hfind htype
    | step_builtin f C ef tyargs rargs ty k e m vargs t vres m' hleft hargs hcall =>
        exact shape_builtin2 hfocus hleft hargs hcall
  · refine ⟨q, q', .refl _, .inr h, .refl _, ?_⟩
    intro t₁ u₁ h1 _
    refine ⟨u₁, ?_, .refl _⟩
    rcases h1 with h1 | h1
    · exfalso
      cases q
      all_goals first
        | exact no_estep_val (sstep_exprState_val h) h1
        | cases h1
    · exact .inr h1


/-- Pure executions preserve the R2 runtime invariant until `Stuckstate`
(program-level R2 hypotheses, as fed by the R2 checker). -/
theorem ps_invariant2_of_program {p : CsyntaxProgram}
    (hgood : RuntimeWFR2.ProgramGood2 p) (hnv : VerifierWFProofs.ProgramNonvolatile p)
    {s s' : CState}
    (hs : RuntimeInvariantR2.StateInvariant2 (globalenvC p) s)
    (h : PS S (globalenvC p) s s') (hne : s' ≠ .Stuckstate) :
    RuntimeInvariantR2.StateInvariant2 (globalenvC p) s' := by
  induction h with
  | refl => exact hs
  | @step s₁ s₂ s₃ hp hrest ih =>
      by_cases h2 : s₂ = .Stuckstate
      · subst h2
        cases hrest with
        | refl => exact absurd rfl hne
        | step hp' _ => cases hp'
      · exact ih (RuntimeInvariantR2.stateInvariant2_step_of_program hgood hnv
          (pstep_step hp) hs h2) hne

/-- **`t_shape2_of_program`.**  The `t_shape` obligation of the reflection
framework from the R2 runtime invariant, under the program-level R2
hypotheses. -/
theorem t_shape2_of_program {p : CsyntaxProgram}
    (hgood : RuntimeWFR2.ProgramGood2 p) (hnv : VerifierWFProofs.ProgramNonvolatile p)
    {q q' : CState} {t : Trace}
    (hinv : RuntimeInvariantR2.StateInvariant2 (globalenvC p) q)
    (h : Cstrategy.Step S (globalenvC p) q t q') :
    Shape S (globalenvC p) q t q' :=
  t_shape2_of (fun _ hv hne =>
    focusOK_of_stateInvariant2 (ps_invariant2_of_program hgood hnv hinv hv hne)) h

/-- **`t_shape2`.**  R2 counterpart of `CsemStrategyShape.t_shape` for
verifier-accepted programs. -/
theorem t_shape2 {firstUnused : Ident} {p : CsyntaxProgram}
    (hwf : VerifierWF.Wf firstUnused p) {q q' : CState} {t : Trace}
    (hinv : RuntimeInvariantR2.StateInvariant2 (globalenvC p) q)
    (h : Cstrategy.Step S (globalenvC p) q t q') :
    Shape S (globalenvC p) q t q' :=
  t_shape2_of_program (RuntimeInvariantR2.wf_programGood2 hwf)
    (VerifierWFProofs.wf_nonvolatile hwf) hinv h

end CsemStrategyShapeR2
end SafeCompCert
