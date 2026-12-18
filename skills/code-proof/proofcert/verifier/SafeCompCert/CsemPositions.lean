/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemPureStep
import SafeCompCert.ContextPair
import SafeCompCert.PureCsem

/-!
# Relative positions of two Csem redexes

Readiness facts shared by the confluence proofs: a head redex has only values
and locations in its context positions (`ChildrenReady`), so a redex cannot
strictly contain another redex (`inside_ready`), and ready subexpressions are
immediately safe and irreducible.  `Nested` and `Disjoint` are the two
relative positions of foci consumed by `CsemConfluence.join_core`; the
classification of two decompositions under the R2 discipline is
`CsemPositionsR2.classify2`.
-/

namespace SafeCompCert
namespace CsemPositions

open CompCert
open WfCsemStrategy

/-! ## Ready subexpressions -/

def IsVal : Expr → Prop
  | .Eval _ _ => True
  | _ => False

def IsLoc : Expr → Prop
  | .Eloc _ _ _ _ => True
  | _ => False

def AllVals : Exprlist → Prop
  | .Enil => True
  | .Econs e es => IsVal e ∧ AllVals es

/-- A subexpression in normal form for its kind. -/
def Ready : Kind → Expr → Prop
  | .RV, h => IsVal h
  | .LV, h => IsLoc h

/-- Every context position of the head constructor is in normal form. -/
def ChildrenReady : Expr → Prop
  | .Efield e _ _ | .Ederef e _ | .Eunop _ e _ | .Ecast e _
  | .Eseqand e _ _ | .Eseqor e _ _ | .Econdition e _ _ _
  | .Ecomma e _ _ | .Eparen e _ _ => IsVal e
  | .Evalof e _ | .Eaddrof e _ | .Epostincr _ e _ => IsLoc e
  | .Ebinop _ e₁ e₂ _ => IsVal e₁ ∧ IsVal e₂
  | .Eassign e₁ e₂ _ | .Eassignop _ e₁ e₂ _ _ => IsLoc e₁ ∧ IsVal e₂
  | .Ecall callee args _ => IsVal callee ∧ AllVals args
  | .Ebuiltin _ _ args _ => AllVals args
  | _ => True

/-- A head redex of the given kind. -/
def HasRed (S : ExtSpec) (ge : CGenv) (env : CEnv) (m : Mem) : Kind → Expr → Prop
  | .LV, a => ∃ a' m', Lred ge env a m a' m'
  | .RV, a => (∃ t a' m', Rred S ge a m t a' m') ∨
      (∃ fd args ty, Callred ge a m fd args ty)

theorem castArguments_allVals {m : Mem} {el : Exprlist} {tys : List CType}
    {vs : List Val} (h : CastArguments m el tys vs) : AllVals el := by
  induction h <;> simp_all [AllVals, IsVal]

theorem hasRed_childrenReady {S : ExtSpec} {ge : CGenv} {env : CEnv} {m : Mem}
    {K : Kind} {a : Expr} (h : HasRed S ge env m K a) : ChildrenReady a := by
  cases K with
  | LV =>
      obtain ⟨_, _, h⟩ := h
      cases h <;> trivial
  | RV =>
      rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      · cases h <;> simp [ChildrenReady, IsVal, IsLoc]
        case red_builtin hcast _ => exact castArguments_allVals hcast
      · cases h with
        | red_call _ _ _ _ _ _ _ _ _ _ _ hcast _ _ =>
            exact ⟨trivial, castArguments_allVals hcast⟩

theorem red_hasRed {S : ExtSpec} {ge : CGenv} {env : CEnv} {m m' : Mem}
    {K : Kind} {a a' : Expr} (h : CsemPureStep.Red S ge env m K a a' m') :
    HasRed S ge env m K a := by
  cases h with
  | lred h => exact ⟨_, _, h⟩
  | rred h _ => exact Or.inl ⟨_, _, _, h⟩

theorem ctx_ready {k1 k2 : Kind} {D : Expr → Expr} {h : Expr}
    (hC : Context k1 k2 D) (hr : Ready k2 (D h)) :
    k1 = k2 ∧ ∀ x, D x = x := by
  cases hC <;> simp_all [Ready, IsVal, IsLoc]

theorem ctxlist_allVals {k : Kind} {D : Expr → Exprlist} {h : Expr}
    (hC : Contextlist k D) (hr : AllVals (D h)) : k = .RV ∧ IsVal h := by
  induction ContextPair.ListApplication.ofContextlist hC with
  | head C tail proof =>
      have hv : Ready .RV (C h) := hr.1
      obtain ⟨rfl, hid⟩ := ctx_ready proof hv
      exact ⟨rfl, by simpa [hid, Ready] using hv⟩
  | tail head C proof ih =>
      exact ih proof.toContextlist hr.2

theorem ready_of_ctx_val {k : Kind} {C : Expr → Expr} {h : Expr}
    (hC : Context k .RV C) (hv : IsVal (C h)) : Ready k h := by
  obtain ⟨rfl, hid⟩ := ctx_ready (h := h) hC hv
  simpa [Ready, hid] using hv

theorem ready_of_ctx_loc {k : Kind} {C : Expr → Expr} {h : Expr}
    (hC : Context k .LV C) (hv : IsLoc (C h)) : Ready k h := by
  obtain ⟨rfl, hid⟩ := ctx_ready (h := h) hC hv
  simpa [Ready, hid] using hv

/-- Inside a constructor whose context positions are ready, a context either
is the identity or selects a ready subexpression. -/
theorem inside_ready {k1 k2 : Kind} {D : Expr → Expr} {h : Expr}
    (hC : Context k1 k2 D) (hr : ChildrenReady (D h)) :
    (k1 = k2 ∧ ∀ x, D x = x) ∨ Ready k1 h := by
  cases hC with
  | ctx_top => exact Or.inl ⟨rfl, fun _ => rfl⟩
  | ctx_deref C _ p | ctx_field C _ _ p | ctx_unop C _ _ p
  | ctx_cast C _ p | ctx_seqand C _ _ p | ctx_seqor C _ _ p
  | ctx_condition C _ _ _ p | ctx_call_left C _ _ p | ctx_comma C _ _ p
  | ctx_paren C _ _ p | ctx_binop_left C _ _ _ p
  | ctx_assign_right C _ _ p | ctx_assignop_right C _ _ _ _ p =>
      exact Or.inr (ready_of_ctx_val p (by simp_all [ChildrenReady]))
  | ctx_binop_right C _ _ _ p =>
      exact Or.inr (ready_of_ctx_val p hr.2)
  | ctx_rvalof C _ p | ctx_addrof C _ p | ctx_postincr C _ _ p
  | ctx_assign_left C _ _ p | ctx_assignop_left C _ _ _ _ p =>
      exact Or.inr (ready_of_ctx_loc p (by simp_all [ChildrenReady]))
  | ctx_call_right C _ _ p =>
      obtain ⟨rfl, hv⟩ := ctxlist_allVals p hr.2
      exact Or.inr hv
  | ctx_builtin C _ _ _ p =>
      obtain ⟨rfl, hv⟩ := ctxlist_allVals p hr
      exact Or.inr hv

theorem context_immSafe {S : ExtSpec} {ge : CGenv} {env : CEnv} {m : Mem}
    {k1 k2 : Kind} {D : Expr → Expr} {a : Expr}
    (hC : Context k1 k2 D) (h : HasRed S ge env m k1 a) :
    ImmSafe S ge env k2 (D a) m := by
  cases k1 with
  | LV =>
      obtain ⟨_, _, h⟩ := h
      exact .imm_safe_lred _ _ _ _ _ _ h hC
  | RV =>
      rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      · exact .imm_safe_rred _ _ _ _ _ _ _ h hC
      · exact .imm_safe_callred _ _ _ _ _ _ _ h hC

theorem ready_immSafe {S : ExtSpec} {ge : CGenv} {env : CEnv} {m : Mem}
    {k : Kind} {h : Expr} (hr : Ready k h) : ImmSafe S ge env k h m := by
  cases k <;> cases h <;> simp [Ready, IsVal, IsLoc] at hr
  · exact .imm_safe_loc _ _ _ _ _
  · exact .imm_safe_val _ _ _

theorem ready_not_hasRed {S : ExtSpec} {ge : CGenv} {env : CEnv} {m : Mem}
    {k : Kind} {h : Expr} (hr : Ready k h) : ¬ HasRed S ge env m k h := by
  cases k <;> cases h <;> simp [Ready, IsVal, IsLoc] at hr
  · rintro ⟨_, _, h⟩; cases h
  · rintro (⟨_, _, _, h⟩ | ⟨_, _, _, h⟩) <;> cases h

theorem ready_not_red {S : ExtSpec} {ge : CGenv} {env : CEnv} {m m' : Mem}
    {k : Kind} {h h' : Expr} (hr : Ready k h) :
    ¬ CsemPureStep.Red S ge env m k h h' m' :=
  fun hred => ready_not_hasRed hr (red_hasRed hred)

/-! ## Flattened classification -/

/-- The second focus lies inside (or at) the first. -/
def Nested (k1 k2 : Kind) (C1 : Expr → Expr) (h1 : Expr)
    (C2 : Expr → Expr) (h2 : Expr) : Prop :=
  ∃ inner, Context k1 k2 inner ∧ h2 = inner h1 ∧ ∀ x, C1 x = C2 (inner x)

/-- Two effect-free foci at distinct positions of a two-hole context. -/
def Disjoint (tk k1 k2 : Kind) (C1 : Expr → Expr) (h1 : Expr)
    (C2 : Expr → Expr) (h2 : Expr) : Prop :=
  VerifierWF.EffectFree h1 ∧ VerifierWF.EffectFree h2 ∧
    ∃ D : Expr → Expr → Expr, (∀ x, C1 x = D x h2) ∧ (∀ y, C2 y = D h1 y) ∧
      (∀ y, Context k1 tk (fun x => D x y)) ∧ (∀ x, Context k2 tk (D x))

theorem Disjoint.symm {tk k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (h : Disjoint tk k1 k2 C1 h1 C2 h2) : Disjoint tk k2 k1 C2 h2 C1 h1 := by
  obtain ⟨f1, f2, D, e1, e2, c1, c2⟩ := h
  exact ⟨f2, f1, fun x y => D y x, e2, e1, c2, c1⟩

end CsemPositions
end SafeCompCert
