/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemPositions
import SafeCompCert.EstepClassification
import SafeCompCert.LocalConfluence
import SafeCompCert.ConfluentReflection

/-!
# Pure-step joins for Csem

Invariant-free building blocks of the Csem local confluence argument, reused by
`CsemConfluenceR2`:

* `PJoin`: two states close in one pure step each, or one is `Stuckstate` and
  is reached in one pure step from the other.
* `join_core`: two pure transitions whose foci are nested or disjoint (under a
  nonvolatile expression) give equal states or a `PJoin`.
* `stuckstate_nostep`, `stuckstate_stuck`, `pjoin_join`: the `Stuckstate`
  facts and the bridge to `ConfluentReflection.Join`.
-/

namespace SafeCompCert
namespace CsemConfluence

open CompCert
open CompCert.Smallstep
open WfCsemStrategy
open VerifierWFProofs
open CsemPureStep
open CsemPositions

variable {S : ExtSpec} {ge : CGenv}

/-! ## Head reductions -/

theorem red_det {env : CEnv} {m m1 m2 : Mem} {K : Kind} {a a1 a2 : Expr}
    (hnv : NonvolatileExpr a)
    (h1 : Red S ge env m K a a1 m1) (h2 : Red S ge env m K a a2 m2) :
    a1 = a2 ∧ m1 = m2 := by
  cases h1 with
  | lred h1 =>
      cases h2 with
      | lred h2 => exact LocalConfluence.lred_deterministic h1 h2
  | rred h1 hb =>
      cases h2 with
      | rred h2 _ =>
          cases EstepClassification.sameRred_classify hnv h1 h2 with
          | equal _ ha hm => exact ⟨ha, hm⟩
          | external hf => cases hf; exact absurd trivial hb

theorem red_memory {env : CEnv} {m m' : Mem} {K : Kind} {a a' : Expr}
    (hfree : VerifierWF.EffectFree a) (h : Red S ge env m K a a' m') : m' = m := by
  cases h with
  | lred h => exact PureCsem.lred_memory_unchanged h
  | rred h _ => exact PureCsem.effectFree_rred_memory_unchanged hfree h

/-- A nonvolatile r-value head reduction other than a builtin is silent. -/
theorem rred_silent {m m' : Mem} {t : Trace} {a a' : Expr}
    (hnv : NonvolatileExpr a) (hb : ¬ IsBuiltin a)
    (h : Rred S ge a m t a' m') : t = E0 := by
  cases h with
  | red_rvalof _ _ _ ty _ _ _ hd =>
      simp only [NonvolatileExpr] at hnv
      exact PureCsem.derefLoc_nonvolatile_silent
        (NonvolatileCsem.typeIsVolatile_false_of_typeNonvolatile hnv.2) hd
  | red_assign _ _ ty1 _ _ _ _ _ _ _ _ _ ha =>
      simp only [NonvolatileExpr] at hnv
      have := NonvolatileCsem.typeIsVolatile_false_of_typeNonvolatile hnv.2.2
      cases ha <;> simp_all
  | red_assignop _ _ _ ty1 _ _ _ _ _ _ _ hd =>
      simp only [NonvolatileExpr] at hnv
      exact PureCsem.derefLoc_nonvolatile_silent
        (NonvolatileCsem.typeIsVolatile_false_of_typeNonvolatile hnv.1) hd
  | red_postincr _ _ _ ty _ _ _ _ _ hd _ =>
      simp only [NonvolatileExpr] at hnv
      exact PureCsem.derefLoc_nonvolatile_silent
        (NonvolatileCsem.typeIsVolatile_false_of_typeNonvolatile hnv.1) hd
  | red_builtin => exact absurd trivial hb
  | _ => rfl

/-! ## Inversion of pure transitions -/

/-- The outcome of a pure transition at a given focus. -/
def Out (S : ExtSpec) (ge : CGenv) (f : Function) (k : Cont) (env : CEnv)
    (m : Mem) (C : Expr → Expr) (a : Expr) (K : Kind) (s' : CState) : Prop :=
  (∃ a' m', Red S ge env m K a a' m' ∧ s' = .ExprState f (C a') k env m') ∨
    (¬ ImmSafe S ge env K a m ∧ s' = .Stuckstate)

theorem pstep_inv {f : Function} {E : Expr} {k : Cont} {env : CEnv} {m : Mem}
    {s' : CState} (h : PStep S ge (.ExprState f E k env m) s') :
    ∃ C a K, Context K .RV C ∧ E = C a ∧ Out S ge f k env m C a K s' := by
  generalize hs : CState.ExprState f E k env m = s at h
  cases h with
  | red C f' a k' env' m' a' m'' K hC hr =>
      simp only [CState.ExprState.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact ⟨C, a, K, hC, rfl, Or.inl ⟨a', m'', hr, rfl⟩⟩
  | stuck C f' a k' env' m' K hC hns =>
      simp only [CState.ExprState.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact ⟨C, a, K, hC, rfl, Or.inr ⟨hns, rfl⟩⟩

theorem pstep_source {s s' : CState} (h : PStep S ge s s') :
    ∃ f E k env m, s = .ExprState f E k env m := by
  cases h <;> exact ⟨_, _, _, _, _, rfl⟩

theorem Out.not_ready {f : Function} {k : Cont} {env : CEnv} {m : Mem}
    {C : Expr → Expr} {a : Expr} {K : Kind} {s' : CState}
    (o : Out S ge f k env m C a K s') (hr : Ready K a) : False := by
  rcases o with ⟨_, _, hred, _⟩ | ⟨hns, _⟩
  · exact ready_not_red hr hred
  · exact hns (ready_immSafe hr)

theorem Out.pstep {f : Function} {k : Cont} {env : CEnv} {m : Mem}
    {C : Expr → Expr} {a : Expr} {K : Kind} {s' : CState}
    (hC : Context K .RV C) (o : Out S ge f k env m C a K s') :
    PStep S ge (.ExprState f (C a) k env m) s' := by
  rcases o with ⟨a', m', hred, rfl⟩ | ⟨hns, rfl⟩
  · exact .red C f a k env m a' m' K hC hred
  · exact .stuck C f a k env m K hC hns

/-- `IsBuiltin` holds of `Ebuiltin` only, and `effectFreeExpr` answers `false` there. -/
theorem builtin_not_effectFree {a : Expr} (hb : IsBuiltin a) :
    ¬ VerifierWF.EffectFree a := by
  intro hef
  cases a
  case Ebuiltin ef targs rargs ty =>
    have hfalse : VerifierWF.effectFreeExpr (.Ebuiltin ef targs rargs ty) = false := by
      rw [VerifierWF.effectFreeExpr]
    exact Bool.false_ne_true (hfalse.symm.trans hef)
  all_goals exact hb

theorem builtin_no_red {env : CEnv} {m m' : Mem} {a a' : Expr}
    (hb : IsBuiltin a) : ¬ Red S ge env m .RV a a' m' := by
  intro h; cases h with
  | rred _ hnb => exact hnb hb

theorem callred_no_red {env : CEnv} {m m' : Mem} {a a' : Expr}
    {fd : CFundefC} {args : List Val} {ty : CType}
    (hc : Callred ge a m fd args ty) : ¬ Red S ge env m .RV a a' m' := by
  intro h; cases h with
  | rred h _ => cases hc; cases h

theorem sstep_exprState_val {f : Function} {E : Expr} {k : Cont} {env : CEnv}
    {m : Mem} {t : Trace} {s' : CState}
    (h : Sstep S ge (.ExprState f E k env m) t s') : IsVal E := by
  generalize hs : CState.ExprState f E k env m = s at h
  cases h <;> simp_all <;> (obtain ⟨-, rfl, -⟩ := hs; trivial)

/-! ## Joining two pure transitions -/

def PJoin (S : ExtSpec) (ge : CGenv) (s₁ s₂ : CState) : Prop :=
  (∃ s₃, PStep S ge s₁ s₃ ∧ PStep S ge s₂ s₃) ∨
    (s₁ = .Stuckstate ∧ PStep S ge s₂ s₁) ∨
    (s₂ = .Stuckstate ∧ PStep S ge s₁ s₂)

theorem PJoin.symm {s₁ s₂ : CState} (h : PJoin S ge s₁ s₂) : PJoin S ge s₂ s₁ := by
  rcases h with ⟨s₃, h1, h2⟩ | h | h
  · exact Or.inl ⟨s₃, h2, h1⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- Join for two foci that are nested (the second contains the first) or
disjoint. -/
theorem join_core {f : Function} {k : Cont} {env : CEnv} {m : Mem}
    {C1 C2 : Expr → Expr} {a1 a2 : Expr} {K1 K2 : Kind} {s₁ s₂ : CState}
    (hnv : NonvolatileExpr (C1 a1))
    (hC1 : Context K1 .RV C1) (hC2 : Context K2 .RV C2)
    (hcls : Nested K1 K2 C1 a1 C2 a2 ∨ Disjoint .RV K1 K2 C1 a1 C2 a2)
    (o1 : Out S ge f k env m C1 a1 K1 s₁) (o2 : Out S ge f k env m C2 a2 K2 s₂) :
    s₁ = s₂ ∨ PJoin S ge s₁ s₂ := by
  rcases hcls with ⟨i, hi, rfl, hc⟩ | ⟨f1, f2, D, e1, e2, c1, c2⟩
  · rcases o2 with ⟨a2', m2', hr2, rfl⟩ | ⟨hns2, rfl⟩
    · rcases inside_ready hi (hasRed_childrenReady (red_hasRed hr2)) with
        ⟨rfl, hid⟩ | hr
      · rw [hid] at hr2
        rcases o1 with ⟨a1', m1', hr1, rfl⟩ | ⟨hns1, _⟩
        · obtain ⟨rfl, rfl⟩ := red_det
            (NonvolatileCsem.nonvolatile_of_context hC1 a1 hnv) hr1 hr2
          exact Or.inl (by rw [hc, hid])
        · exact (hns1 (context_immSafe (.ctx_top _) (red_hasRed hr2))).elim
      · exact (o1.not_ready hr).elim
    · rcases o1 with ⟨a1', m1', hr1, rfl⟩ | ⟨_, rfl⟩
      · exact (hns2 (context_immSafe hi (red_hasRed hr1))).elim
      · exact Or.inl rfl
  · rcases o1 with ⟨a1', m1', hr1, rfl⟩ | ⟨hns1, rfl⟩ <;>
      rcases o2 with ⟨a2', m2', hr2, rfl⟩ | ⟨hns2, rfl⟩
    · have := red_memory f1 hr1; subst m1'
      have := red_memory f2 hr2; subst m2'
      refine Or.inr (Or.inl ⟨.ExprState f (D a1' a2') k env m, ?_, ?_⟩)
      · rw [e1]; exact .red (D a1') f a2 k env m a2' m K2 (c2 a1') hr2
      · rw [e2]; exact .red (fun x => D x a2') f a1 k env m a1' m K1 (c1 a2') hr1
    · have := red_memory f1 hr1; subst m1'
      refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
      rw [e1]; exact .stuck (D a1') f a2 k env m K2 (c2 a1') hns2
    · have := red_memory f2 hr2; subst m2'
      refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
      rw [e2]; exact .stuck (fun x => D x a2') f a1 k env m K1 (c1 a2') hns1
    · exact Or.inl rfl

/-! ## The local confluence hypothesis -/

theorem stuckstate_nostep {t : Trace} {s' : CState} :
    ¬ Step S ge .Stuckstate t s' := by
  rintro (h | h) <;> cases h

theorem stuckstate_stuck (p : CsyntaxProgram) :
    Safety.Stuck (Csem.semantics S p) .Stuckstate := by
  refine ⟨fun t s' h => stuckstate_nostep (S := S) (ge := globalenvC p) h, ?_⟩
  intro r h; cases h

theorem pjoin_join {p : CsyntaxProgram} {s₁ s₂ : CState}
    (h : PJoin S (globalenvC p) s₁ s₂) :
    ConfluentReflection.Join (Csem.semantics S p) (PStep S (globalenvC p)) s₁ s₂ := by
  rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨stuckstate_stuck p, h⟩)
  · exact Or.inr (Or.inr ⟨stuckstate_stuck p, h⟩)

end CsemConfluence
end SafeCompCert
