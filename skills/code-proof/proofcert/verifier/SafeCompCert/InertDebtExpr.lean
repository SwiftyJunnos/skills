/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemPositions

/-!
# Inert debt, expression level (R2 spike, U6a)

R2 lets an unordered node contain one effectful operand next to *inert*
siblings: constants, `sizeof`/`alignof`, `&x` of a bound variable, the
decaying rvalue of an array/struct/function variable, a runtime
`Eloc .Full`.  Their Csem reductions (`InertRed`) are memory independent,
silent and deterministic.  This file studies inert steps at an arbitrary
position of an expression (`IStep`, `IStepN`):

* `classify0`: the position classification of `CsemPositions.classify`
  without any well-formedness hypothesis (nested / nested / disjoint);
* `istep_strip`, `istepN_strip`: an inert step commutes with **any** Csem
  expression step (`Estep`: `Lred`, `Rred`, `Callred`, `step_stuck`) from
  the same state.  Either the Csem step *is* the inert step (same position,
  same result by determinism), or it fires at a disjoint position and the two
  orders close; for a call the inert debt moves into the `Kcall` frame;
* `istepN_split`: inert steps never touch a *frozen* subterm (a ready call
  or builtin), so they factor through its context.
-/

namespace SafeCompCert
namespace InertDebt

open CompCert
open CsemPositions

/-! `decays` (the access modes whose rvalue use yields the address itself,
without a load) is defined in `SafeCompCert.VerifierWFCore`. -/

/-- Memory-independent inert head reductions, all silent. -/
inductive InertRed (ge : CGenv) (e : CEnv) : Kind → Expr → Expr → Prop where
  | var_local {x : Ident} {b : Block} {ty : CType} :
      e.get x = some (b, ty) →
      InertRed ge e .LV (.Evar x ty) (.Eloc b Ptrofs.zero .Full ty)
  | var_global {x : Ident} {b : Block} {ty : CType} :
      e.get x = none → Genv.findSymbol ge.genvGenv x = some b →
      InertRed ge e .LV (.Evar x ty) (.Eloc b Ptrofs.zero .Full ty)
  | addrof {b : Block} {o : Ptrofs} {ty ty' : CType} :
      InertRed ge e .RV (.Eaddrof (.Eloc b o .Full ty) ty') (.Eval (.Vptr b o) ty')
  | rvalof_decay {b : Block} {o : Ptrofs} {ty : CType} :
      decays ty = true →
      InertRed ge e .RV (.Evalof (.Eloc b o .Full ty) ty) (.Eval (.Vptr b o) ty)
  | sizeof {t ty : CType} :
      InertRed ge e .RV (.Esizeof t ty)
        (.Eval (Val.Vptrofs (Ptrofs.repr (sizeof ge.genvCenv t))) ty)
  | alignof {t ty : CType} :
      InertRed ge e .RV (.Ealignof t ty)
        (.Eval (Val.Vptrofs (Ptrofs.repr (alignof ge.genvCenv t))) ty)

/-- One inert reduction at any position of an r-value expression. -/
def IStep (ge : CGenv) (e : CEnv) (a a' : Expr) : Prop :=
  ∃ (C : Expr → Expr) (K : Kind) (r r' : Expr),
    Context K .RV C ∧ InertRed ge e K r r' ∧ a = C r ∧ a' = C r'

/-- `n` inert reductions. -/
inductive IStepN (ge : CGenv) (e : CEnv) : Nat → Expr → Expr → Prop where
  | zero (a : Expr) : IStepN ge e 0 a a
  | succ {n : Nat} {a b c : Expr} : IStep ge e a b → IStepN ge e n b c → IStepN ge e (n + 1) a c

variable {S : ExtSpec} {ge : CGenv} {e : CEnv}

/-! ## Head facts -/

namespace InertRed

theorem not_ready {K : Kind} {r r' : Expr} (h : InertRed ge e K r r') : ¬ Ready K r := by
  cases h <;> simp [Ready, IsVal, IsLoc]

theorem decays_derefLoc {ty : CType} (hd : decays ty = true) {m : Mem} {b : Block} {o : Ptrofs} :
    DerefLoc ge ty m b o .Full E0 (.Vptr b o) := by
  unfold decays at hd
  split at hd
  · exact .deref_loc_reference (by assumption)
  · exact .deref_loc_copy (by assumption)
  · cases hd

/-- An inert reduction is a pure Csem head reduction in every memory. -/
theorem red {K : Kind} {r r' : Expr} (h : InertRed ge e K r r') (m : Mem) :
    CsemPureStep.Red S ge e m K r r' m := by
  cases h with
  | var_local hx => exact .lred (.red_var_local _ _ _ _ hx)
  | var_global hx hs => exact .lred (.red_var_global _ _ _ _ hx hs)
  | addrof => exact .rred (.red_addrof _ _ _ _ _) (by simp [CsemPureStep.IsBuiltin])
  | rvalof_decay hd =>
      exact .rred (.red_rvalof _ _ _ _ _ _ _ (decays_derefLoc hd))
        (by simp [CsemPureStep.IsBuiltin])
  | sizeof => exact .rred (.red_sizeof _ _ _) (by simp [CsemPureStep.IsBuiltin])
  | alignof => exact .rred (.red_alignof _ _ _) (by simp [CsemPureStep.IsBuiltin])

theorem hasRed {K : Kind} {r r' : Expr} (h : InertRed ge e K r r') (m : Mem) :
    HasRed S ge e m K r :=
  red_hasRed (h.red (S := S) m)

theorem immSafe {K : Kind} {r r' : Expr} (h : InertRed ge e K r r') (m : Mem) :
    ImmSafe S ge e K r m :=
  context_immSafe (.ctx_top _) (h.hasRed m)

theorem childrenReady {K : Kind} {r r' : Expr} (h : InertRed ge e K r r') :
    ChildrenReady r := by
  cases h <;> simp [ChildrenReady, IsLoc]

theorem lred_eq {r r' r'' : Expr} {m m' : Mem} (h : InertRed ge e .LV r r')
    (hl : Lred ge e r m r'' m') : r'' = r' ∧ m' = m := by
  have hl' : Lred ge e r m r' m := by
    cases h with
    | var_local hx => exact .red_var_local _ _ _ _ hx
    | var_global hx hs => exact .red_var_global _ _ _ _ hx hs
  have := LocalConfluence.lred_deterministic hl hl'
  exact ⟨this.1, this.2⟩

private theorem derefLoc_decays {ty : CType} (hd : decays ty = true) {m : Mem} {b : Block}
    {o : Ptrofs} {t : Trace} {v : Val} (h : DerefLoc ge ty m b o .Full t v) :
    t = E0 ∧ v = .Vptr b o := by
  unfold decays at hd
  cases h <;> simp_all

theorem rred_eq {r r' r'' : Expr} {m m' : Mem} {t : Trace} (h : InertRed ge e .RV r r')
    (hr : Rred S ge r m t r'' m') : t = E0 ∧ r'' = r' ∧ m' = m := by
  cases h with
  | addrof => cases hr; exact ⟨rfl, rfl, rfl⟩
  | rvalof_decay hd =>
      cases hr with
      | red_rvalof _ _ _ _ _ _ _ hdl =>
          obtain ⟨rfl, rfl⟩ := derefLoc_decays hd hdl
          exact ⟨rfl, rfl, rfl⟩
  | sizeof => cases hr; exact ⟨rfl, rfl, rfl⟩
  | alignof => cases hr; exact ⟨rfl, rfl, rfl⟩

theorem not_callred {r r' : Expr} {m : Mem} {fd : CFundefC} {vs : List Val} {ty : CType}
    (h : InertRed ge e .RV r r') : ¬ Callred ge r m fd vs ty := by
  intro hc; cases hc; cases h

theorem det {K : Kind} {r r₁ r₂ : Expr} (h₁ : InertRed ge e K r r₁) (h₂ : InertRed ge e K r r₂) :
    r₁ = r₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

end InertRed

/-! ## Position classification without well-formedness -/

/-- Two foci at distinct positions of a two-hole context. -/
def Disjoint0 (tk k1 k2 : Kind) (C1 : Expr → Expr) (h1 : Expr)
    (C2 : Expr → Expr) (h2 : Expr) : Prop :=
  ∃ D : Expr → Expr → Expr, (∀ x, C1 x = D x h2) ∧ (∀ y, C2 y = D h1 y) ∧
    (∀ y, Context k1 tk (fun x => D x y)) ∧ (∀ x, Context k2 tk (D x))

def Class0 (tk k1 k2 : Kind) (C1 : Expr → Expr) (h1 : Expr)
    (C2 : Expr → Expr) (h2 : Expr) : Prop :=
  Nested k1 k2 C1 h1 C2 h2 ∨ Nested k2 k1 C2 h2 C1 h1 ∨
    Disjoint0 tk k1 k2 C1 h1 C2 h2

theorem Disjoint0.symm {tk k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (h : Disjoint0 tk k1 k2 C1 h1 C2 h2) : Disjoint0 tk k2 k1 C2 h2 C1 h1 := by
  obtain ⟨D, e1, e2, c1, c2⟩ := h
  exact ⟨fun x y => D y x, e2, e1, c2, c1⟩

theorem Class0.symm {tk k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (h : Class0 tk k1 k2 C1 h1 C2 h2) : Class0 tk k2 k1 C2 h2 C1 h1 := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

theorem Class0.under {tk mk k1 k2 : Kind} {C1 C2 outer : Expr → Expr}
    {h1 h2 : Expr} (hout : Context mk tk outer)
    (h : Class0 mk k1 k2 C1 h1 C2 h2) :
    Class0 tk k1 k2 (fun x => outer (C1 x)) h1 (fun x => outer (C2 x)) h2 := by
  rcases h with ⟨i, hi, e, hc⟩ | ⟨i, hi, e, hc⟩ | ⟨D, e1, e2, c1, c2⟩
  · exact Or.inl ⟨i, hi, e, fun x => by simp [hc]⟩
  · exact Or.inr (Or.inl ⟨i, hi, e, fun x => by simp [hc]⟩)
  · refine Or.inr (Or.inr ⟨fun x y => outer (D x y),
      fun x => by simp [e1], fun y => by simp [e2], fun y => ?_, fun x => ?_⟩)
    · exact Cstrategy.Context.compose hout (c1 y)
    · exact Cstrategy.Context.compose hout (c2 x)

theorem disjointList_class0 {k1 k2 : Kind} {L R : Expr → Exprlist} {h1 h2 : Expr}
    (h : @ContextPair.DisjointListApplications k1 k2 L h1 R h2) :
    ∃ D : Expr → Expr → Exprlist, (∀ x, L x = D x h2) ∧ (∀ y, R y = D h1 y) ∧
      (∀ y, Contextlist k1 (fun x => D x y)) ∧ (∀ x, Contextlist k2 (D x)) := by
  induction h with
  | @headTail Lc Rc _ _ lp rp =>
      exact ⟨fun x y => .Econs (Lc x) (Rc y), fun _ => rfl, fun _ => rfl,
        fun _ => .ctx_list_head _ _ _ lp,
        fun _ => .ctx_list_tail _ _ _ rp.toContextlist⟩
  | @tailHead Lc Rc _ _ lp rp =>
      exact ⟨fun x y => .Econs (Rc y) (Lc x), fun _ => rfl, fun _ => rfl,
        fun _ => .ctx_list_tail _ _ _ lp.toContextlist,
        fun _ => .ctx_list_head _ _ _ rp⟩
  | inTail head rest ih =>
      obtain ⟨D, e1, e2, c1, c2⟩ := ih
      exact ⟨fun x y => .Econs head (D x y),
        fun x => by simp [e1], fun y => by simp [e2],
        fun y => .ctx_list_tail _ _ _ (c1 y), fun x => .ctx_list_tail _ _ _ (c2 x)⟩

theorem disjoint_class0 {k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (h : @ContextPair.DisjointApplications k1 k2 C1 h1 C2 h2) :
    Disjoint0 .RV k1 k2 C1 h1 C2 h2 := by
  cases h with
  | @binop Lc Rc _ _ op ty lp rp =>
      exact ⟨fun x y => .Ebinop op (Lc x) (Rc y) ty, fun _ => rfl, fun _ => rfl,
        fun _ => .ctx_binop_left _ _ _ _ _ lp,
        fun _ => .ctx_binop_right _ _ _ _ _ rp⟩
  | @assign Lc Rc _ _ ty lp rp =>
      exact ⟨fun x y => .Eassign (Lc x) (Rc y) ty, fun _ => rfl, fun _ => rfl,
        fun _ => .ctx_assign_left _ _ _ _ lp,
        fun _ => .ctx_assign_right _ _ _ _ rp⟩
  | @assignop Lc Rc _ _ op rty ty lp rp =>
      exact ⟨fun x y => .Eassignop op (Lc x) (Rc y) rty ty, fun _ => rfl, fun _ => rfl,
        fun _ => .ctx_assignop_left _ _ _ _ _ _ lp,
        fun _ => .ctx_assignop_right _ _ _ _ _ _ rp⟩
  | @callCalleeArgs Lc Rc _ _ ty cp ap =>
      exact ⟨fun x y => .Ecall (Lc x) (Rc y) ty, fun _ => rfl, fun _ => rfl,
        fun _ => .ctx_call_left _ _ _ _ cp,
        fun _ => .ctx_call_right _ _ _ _ ap.toContextlist⟩
  | callArgs callee ty positions =>
      obtain ⟨D, e1, e2, c1, c2⟩ := disjointList_class0 positions
      exact ⟨fun x y => .Ecall callee (D x y) ty,
        fun x => by simp [e1], fun y => by simp [e2],
        fun y => .ctx_call_right _ _ _ _ (c1 y),
        fun x => .ctx_call_right _ _ _ _ (c2 x)⟩
  | builtinArgs ef tys ty positions =>
      obtain ⟨D, e1, e2, c1, c2⟩ := disjointList_class0 positions
      exact ⟨fun x y => .Ebuiltin ef tys (D x y) ty,
        fun x => by simp [e1], fun y => by simp [e2],
        fun y => .ctx_builtin _ _ _ _ _ (c1 y),
        fun x => .ctx_builtin _ _ _ _ _ (c2 x)⟩

theorem shape_class0 {tk k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (h : @ContextPair.Shape tk k1 k2 C1 h1 C2 h2) :
    Class0 tk k1 k2 C1 h1 C2 h2 := by
  induction h with
  | same C hole proof => exact Or.inl ⟨fun x => x, .ctx_top _, rfl, fun _ => rfl⟩
  | leftNested outer inner hole _ ip => exact Or.inl ⟨inner, ip, rfl, fun _ => rfl⟩
  | rightNested outer inner hole _ ip => exact Or.inr (Or.inl ⟨inner, ip, rfl, fun _ => rfl⟩)
  | disjoint positions => exact Or.inr (Or.inr (disjoint_class0 positions))
  | under op _ ih => exact ih.under op
  | swap _ ih => exact ih.symm

/-- Unconditional classification of two decompositions of one expression. -/
theorem classify0 {tk k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (p1 : Context k1 tk C1) (p2 : Context k2 tk C2) (heq : C1 h1 = C2 h2) :
    Class0 tk k1 k2 C1 h1 C2 h2 :=
  shape_class0 (ContextPair.classify_context_application p1 p2 h1 h2 heq)

/-! ## An inert redex against another focus -/

/-- An inert redex and any other redex of the same expression are at the
same position or disjoint (redexes do not nest). -/
theorem inert_vs_redex {K₁ K₂ : Kind} {C₁ C₂ : Expr → Expr} {r₁ r₁' r₂ : Expr} {m : Mem}
    (hC₁ : Context K₁ .RV C₁) (hC₂ : Context K₂ .RV C₂) (hi : InertRed ge e K₁ r₁ r₁')
    (hr : HasRed S ge e m K₂ r₂) (heq : C₁ r₁ = C₂ r₂) :
    (K₁ = K₂ ∧ r₁ = r₂ ∧ ∀ x, C₁ x = C₂ x) ∨ Disjoint0 .RV K₁ K₂ C₁ r₁ C₂ r₂ := by
  rcases classify0 hC₁ hC₂ heq with ⟨i, hi', rfl, hc⟩ | ⟨i, hi', rfl, hc⟩ | hd
  · rcases inside_ready hi' (hasRed_childrenReady hr) with ⟨rfl, hid⟩ | hready
    · exact Or.inl ⟨rfl, (hid r₁).symm, fun x => by rw [hc, hid]⟩
    · exact absurd hready hi.not_ready
  · rcases inside_ready hi' hi.childrenReady with ⟨rfl, hid⟩ | hready
    · exact Or.inl ⟨rfl, hid r₂, fun x => by rw [hc, hid]⟩
    · exact absurd hr (ready_not_hasRed hready)
  · exact Or.inr hd

/-- A position that is not immediately safe is disjoint from every inert
redex. -/
theorem inert_vs_unsafe {K₁ K₂ : Kind} {C₁ C₂ : Expr → Expr} {r₁ r₁' r₂ : Expr} {m : Mem}
    (hC₁ : Context K₁ .RV C₁) (hC₂ : Context K₂ .RV C₂) (hi : InertRed ge e K₁ r₁ r₁')
    (hns : ¬ ImmSafe S ge e K₂ r₂ m) (heq : C₁ r₁ = C₂ r₂) :
    Disjoint0 .RV K₁ K₂ C₁ r₁ C₂ r₂ := by
  rcases classify0 hC₁ hC₂ heq with ⟨i, hi', rfl, hc⟩ | ⟨i, hi', rfl, hc⟩ | hd
  · exact absurd (context_immSafe hi' (hi.hasRed m)) hns
  · rcases inside_ready hi' hi.childrenReady with ⟨rfl, hid⟩ | hready
    · exact absurd (by rw [← hid r₂]; exact hi.immSafe m) hns
    · exact absurd (ready_immSafe hready) hns
  · exact hd

/-! ## Inert steps -/

theorem IStep.not_val {a b : Expr} (h : IStep ge e a b) : ¬ IsVal a := by
  obtain ⟨C, K, r, r', hC, hi, rfl, rfl⟩ := h
  intro hv
  exact hi.not_ready (ready_of_ctx_val hC hv)

theorem IStep.estep {a b : Expr} {f : Function} {k : Cont} {m : Mem} (h : IStep ge e a b) :
    Estep S ge (.ExprState f a k e m) E0 (.ExprState f b k e m) := by
  obtain ⟨C, K, r, r', hC, hi, rfl, rfl⟩ := h
  cases hi.red (S := S) m with
  | lred hl => exact .step_lred _ _ _ _ _ _ _ _ hl hC
  | rred hr _ => exact .step_rred _ _ _ _ _ _ _ _ _ hr hC

theorem IStepN.trans {n₁ n₂ : Nat} {a b c : Expr} (h₁ : IStepN ge e n₁ a b)
    (h₂ : IStepN ge e n₂ b c) : IStepN ge e (n₁ + n₂) a c := by
  induction h₁ with
  | zero => simpa using h₂
  | succ h _ ih =>
      have := IStepN.succ h (ih h₂)
      rwa [Nat.add_right_comm] at this

theorem IStepN.one {a b : Expr} (h : IStep ge e a b) : IStepN ge e 1 a b :=
  .succ h (.zero _)

theorem IStepN.not_val {n : Nat} {a b : Expr} (h : IStepN ge e (n + 1) a b) : ¬ IsVal a := by
  cases h with
  | succ h _ => exact h.not_val

/-- An inert step inside a disjoint hole of a two-hole context. -/
theorem istep_in_disjoint {k1 : Kind} {D : Expr → Expr → Expr} {r r' y : Expr}
    (hc : ∀ y, Context k1 .RV (fun x => D x y)) (hi : InertRed ge e k1 r r') :
    IStep ge e (D r y) (D r' y) :=
  ⟨fun x => D x y, k1, r, r', hc y, hi, rfl, rfl⟩

/-! ## Strip: an inert step against any Csem expression step -/

/-- Relation between the outcomes of the same Csem expression step taken
before (`s₁`) and after (`s₂`) `n` inert reductions at disjoint positions. -/
inductive Commute (ge : CGenv) (e : CEnv) (f : Function) (k : Cont) (n : Nat) :
    CState → CState → Prop where
  | expr {a₁ a₂ : Expr} {m' : Mem} :
      IStepN ge e n a₁ a₂ →
      Commute ge e f k n (.ExprState f a₁ k e m') (.ExprState f a₂ k e m')
  | call {fd : CFundefC} {vs : List Val} {C₁ C₂ : Expr → Expr} {ty : CType} {m' : Mem} :
      (∀ x, IStepN ge e n (C₁ x) (C₂ x)) →
      Commute ge e f k n (.Callstate fd vs (.Kcall f e C₁ ty k) m')
        (.Callstate fd vs (.Kcall f e C₂ ty k) m')
  | stuck : Commute ge e f k n .Stuckstate .Stuckstate

theorem Commute.trans {f : Function} {k : Cont} {n₁ n₂ : Nat} {s₁ s₂ s₃ : CState}
    (h₁ : Commute ge e f k n₁ s₁ s₂) (h₂ : Commute ge e f k n₂ s₂ s₃) :
    Commute ge e f k (n₁ + n₂) s₁ s₃ := by
  cases h₁ with
  | expr h => cases h₂ with
    | expr h' => exact .expr (h.trans h')
  | call h => cases h₂ with
    | call h' => exact .call fun x => (h x).trans (h' x)
  | stuck => cases h₂; exact .stuck

/-- Every Csem expression step from an expression state ends in a state of
one of the three `Commute` shapes. -/
theorem estep_commute_refl {f : Function} {a : Expr} {k : Cont} {m : Mem} {t : Trace}
    {s : CState} (h : Estep S ge (.ExprState f a k e m) t s) : Commute ge e f k 0 s s := by
  generalize hs : CState.ExprState f a k e m = s₀ at h
  cases h <;> (simp only [CState.ExprState.injEq] at hs; obtain ⟨rfl, -, rfl, rfl, rfl⟩ := hs)
  · exact .expr (.zero _)
  · exact .expr (.zero _)
  · exact .call fun _ => .zero _
  · exact .stuck

/-- Core strip lemma, with the inert redex exposed. -/
theorem istep_strip_core {f : Function} {k : Cont} {m : Mem} {t : Trace} {s₁ : CState}
    {K₁ : Kind} {C₁ : Expr → Expr} {r₁ r₁' : Expr}
    (hC₁ : Context K₁ .RV C₁) (hi : InertRed ge e K₁ r₁ r₁')
    (hs : Estep S ge (.ExprState f (C₁ r₁) k e m) t s₁) :
    (t = E0 ∧ s₁ = .ExprState f (C₁ r₁') k e m) ∨
      ∃ s₂, Estep S ge (.ExprState f (C₁ r₁') k e m) t s₂ ∧ Commute ge e f k 1 s₁ s₂ := by
  generalize hs₀ : CState.ExprState f (C₁ r₁) k e m = s₀ at hs
  cases hs with
  | step_lred C₂ _ r₂ _ _ _ r₂' m' hl hC₂ =>
      simp only [CState.ExprState.injEq] at hs₀
      obtain ⟨rfl, heq, rfl, rfl, rfl⟩ := hs₀
      rcases inert_vs_redex (S := S) hC₁ hC₂ hi ⟨_, _, hl⟩ heq with
        ⟨rfl, rfl, hc⟩ | ⟨D, e1, e2, c1, c2⟩
      · obtain ⟨rfl, rfl⟩ := hi.lred_eq hl
        exact Or.inl ⟨rfl, by rw [hc]⟩
      · refine Or.inr ⟨.ExprState f (D r₁' r₂') k e m', ?_, ?_⟩
        · rw [e1]; exact .step_lred (D r₁') f r₂ k e m r₂' m' hl (c2 r₁')
        · rw [e2]; exact .expr (.one (istep_in_disjoint c1 hi))
  | step_rred C₂ _ r₂ _ _ _ t' r₂' m' hr hC₂ =>
      simp only [CState.ExprState.injEq] at hs₀
      obtain ⟨rfl, heq, rfl, rfl, rfl⟩ := hs₀
      rcases inert_vs_redex (S := S) hC₁ hC₂ hi (Or.inl ⟨_, _, _, hr⟩) heq with
        ⟨rfl, rfl, hc⟩ | ⟨D, e1, e2, c1, c2⟩
      · obtain ⟨rfl, rfl, rfl⟩ := hi.rred_eq hr
        exact Or.inl ⟨rfl, by rw [hc]⟩
      · refine Or.inr ⟨.ExprState f (D r₁' r₂') k e m', ?_, ?_⟩
        · rw [e1]; exact .step_rred (D r₁') f r₂ k e m _ r₂' m' hr (c2 r₁')
        · rw [e2]; exact .expr (.one (istep_in_disjoint c1 hi))
  | step_call C₂ _ r₂ _ _ _ fd vs ty hc hC₂ =>
      simp only [CState.ExprState.injEq] at hs₀
      obtain ⟨rfl, heq, rfl, rfl, rfl⟩ := hs₀
      rcases inert_vs_redex (S := S) hC₁ hC₂ hi (Or.inr ⟨_, _, _, hc⟩) heq with
        ⟨rfl, rfl, _⟩ | ⟨D, e1, e2, c1, c2⟩
      · exact absurd hc hi.not_callred
      · refine Or.inr ⟨.Callstate fd vs (.Kcall f e (D r₁') ty k) m, ?_, ?_⟩
        · rw [e1]; exact .step_call (D r₁') f r₂ k e m fd vs ty hc (c2 r₁')
        · exact .call fun x => by rw [e2]; exact .one (istep_in_disjoint c1 hi)
  | step_stuck C₂ _ r₂ _ _ _ K₂ hC₂ hns =>
      simp only [CState.ExprState.injEq] at hs₀
      obtain ⟨rfl, heq, rfl, rfl, rfl⟩ := hs₀
      obtain ⟨D, e1, e2, c1, c2⟩ := inert_vs_unsafe hC₁ hC₂ hi hns heq
      refine Or.inr ⟨.Stuckstate, ?_, .stuck⟩
      rw [e1]; exact .step_stuck (D r₁') f r₂ k e m K₂ (c2 r₁') hns

/-- **Strip lemma.**  A Csem expression step from `a` either coincides with
the inert step `a → b`, or can be replayed from `b`, the two outcomes being
one inert step apart (in the expression, or in the new `Kcall` frame). -/
theorem istep_strip {f : Function} {k : Cont} {m : Mem} {t : Trace} {s₁ : CState}
    {a b : Expr} (hi : IStep ge e a b) (hs : Estep S ge (.ExprState f a k e m) t s₁) :
    (t = E0 ∧ s₁ = .ExprState f b k e m) ∨
      ∃ s₂, Estep S ge (.ExprState f b k e m) t s₂ ∧ Commute ge e f k 1 s₁ s₂ := by
  obtain ⟨C, K, r, r', hC, hr, rfl, rfl⟩ := hi
  exact istep_strip_core hC hr hs

/-- **Strip lemma, `n` inert steps.**  A Csem expression step from `a`, with
`a →ⁿ b` inert, is either absorbed by the inert sequence or replayed from `b`
with the outcomes `n` inert steps apart. -/
theorem istepN_strip {n : Nat} {f : Function} {k : Cont} {m : Mem} {t : Trace}
    {s₁ : CState} {a b : Expr} (hi : IStepN ge e n a b)
    (hs : Estep S ge (.ExprState f a k e m) t s₁) :
    (∃ n' a', n = n' + 1 ∧ t = E0 ∧ s₁ = .ExprState f a' k e m ∧ IStepN ge e n' a' b) ∨
      ∃ s₂, Estep S ge (.ExprState f b k e m) t s₂ ∧ Commute ge e f k n s₁ s₂ := by
  induction hi generalizing s₁ t with
  | zero => exact Or.inr ⟨s₁, hs, estep_commute_refl hs⟩
  | @succ n a c b hac hcb ih =>
      rcases istep_strip hac hs with ⟨rfl, rfl⟩ | ⟨s₂, hs₂, hcomm⟩
      · exact Or.inl ⟨n, c, rfl, rfl, rfl, hcb⟩
      · rcases ih hs₂ with ⟨n', c', rfl, rfl, rfl, hc'b⟩ | ⟨s₃, hs₃, hcomm'⟩
        · cases hcomm with
          | expr h => exact Or.inl ⟨n' + 1, _, rfl, rfl, rfl, by
              have := h.trans hc'b; rwa [Nat.add_comm] at this⟩
        · refine Or.inr ⟨s₃, hs₃, ?_⟩
          have := hcomm.trans hcomm'
          rwa [Nat.add_comm] at this

/-! ## Split: inert steps factor through a frozen subterm -/

/-- A subterm untouched by inert reductions: not ready, and no inert redex
at any of its context positions. -/
def Frozen (ge : CGenv) (e : CEnv) (K : Kind) (h : Expr) : Prop :=
  ¬ Ready K h ∧ ∀ (K' : Kind) (inner : Expr → Expr) (r r' : Expr),
    Context K' K inner → h = inner r → ¬ InertRed ge e K' r r'

/-- A non-ready subterm with ready children that is not itself an inert
redex is frozen. -/
theorem frozen_of_childrenReady {K : Kind} {h : Expr} (hnr : ¬ Ready K h)
    (hcr : ChildrenReady h) (hn : ∀ h', ¬ InertRed ge e K h h') : Frozen ge e K h := by
  refine ⟨hnr, ?_⟩
  intro K' inner r r' hinner heq hir
  subst heq
  rcases inside_ready hinner hcr with ⟨rfl, hid⟩ | hready
  · exact hn _ (by rw [hid]; exact hir)
  · exact hir.not_ready hready

/-- A head redex that is not itself inert is frozen (its children are
ready). -/
theorem frozen_of_hasRed {K : Kind} {h : Expr} {m : Mem} (hr : HasRed S ge e m K h)
    (hn : ∀ h', ¬ InertRed ge e K h h') : Frozen ge e K h :=
  frozen_of_childrenReady (fun hready => ready_not_hasRed hready hr)
    (hasRed_childrenReady hr) hn

/-- A ready call is frozen. -/
theorem frozen_of_callred {h : Expr} {m : Mem} {fd : CFundefC} {vs : List Val} {ty : CType}
    (hc : Callred ge h m fd vs ty) : Frozen ge e .RV h := by
  refine frozen_of_childrenReady ?_ ?_ fun _ hi => hi.not_callred hc
  · cases hc; simp [Ready, IsVal]
  · cases hc with
    | red_call _ _ _ _ _ _ _ _ _ _ _ hcast _ _ => exact ⟨trivial, castArguments_allVals hcast⟩

/-- A ready builtin is frozen. -/
theorem frozen_of_builtin {h h' : Expr} {m m' : Mem} {t : Trace}
    (hb : CsemPureStep.IsBuiltin h) (hr : Rred S ge h m t h' m') : Frozen ge e .RV h :=
  frozen_of_hasRed (S := S) (Or.inl ⟨_, _, _, hr⟩) fun _ hi => by
    cases hi <;> simp [CsemPureStep.IsBuiltin] at hb

theorem istep_split {K : Kind} {C : Expr → Expr} {h b : Expr}
    (hC : Context K .RV C) (hf : Frozen ge e K h) (hi : IStep ge e (C h) b) :
    ∃ C', Context K .RV C' ∧ b = C' h ∧ ∀ x, IStep ge e (C x) (C' x) := by
  obtain ⟨C₁, K₁, r₁, r₁', hC₁, hr, heq, rfl⟩ := hi
  rcases classify0 hC hC₁ heq with ⟨i, hi', rfl, hc⟩ | ⟨i, hi', rfl, hc⟩ | ⟨D, e1, e2, c1, c2⟩
  · rcases inside_ready hi' hr.childrenReady with ⟨rfl, hid⟩ | hready
    · exact absurd (by rw [← hid h]; exact hr) (hf.2 _ (fun x => x) h _ (.ctx_top _) rfl)
    · exact absurd hready hf.1
  · exact absurd hr (hf.2 _ i r₁ _ hi' rfl)
  · refine ⟨fun x => D x r₁', c1 r₁', by rw [e2], fun x => ?_⟩
    rw [e1]
    exact ⟨D x, K₁, r₁, r₁', c2 x, hr, rfl, rfl⟩

/-- **Split.**  `n` inert steps from `C h`, `h` frozen, act on `C` only. -/
theorem istepN_split {n : Nat} {K : Kind} {C : Expr → Expr} {h b : Expr}
    (hC : Context K .RV C) (hf : Frozen ge e K h) (hi : IStepN ge e n (C h) b) :
    ∃ C', Context K .RV C' ∧ b = C' h ∧ ∀ x, IStepN ge e n (C x) (C' x) := by
  generalize hx : C h = a at hi
  induction hi generalizing C with
  | zero => subst hx; exact ⟨C, hC, rfl, fun x => .zero _⟩
  | succ hab _ ih =>
      subst hx
      obtain ⟨C₁, hC₁, rfl, hstep⟩ := istep_split hC hf hab
      obtain ⟨C₂, hC₂, rfl, hsteps⟩ := ih hC₁ rfl
      exact ⟨C₂, hC₂, rfl, fun x => .succ (hstep x) (hsteps x)⟩

end InertDebt
end SafeCompCert
