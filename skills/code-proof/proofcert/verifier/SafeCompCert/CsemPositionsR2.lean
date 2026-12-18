/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.InertSem

/-!
# Relative positions of two Csem redexes under the R2 discipline (U5)

R2 generalisation of `CsemPositions`.  Under the old discipline
(`NoUnsequencedEffects`) two disjoint foci of one expression are both
effect-free.  Under `UnorderedR2.NoUnseqR2 B` the operands of an unordered
node are only pairwise `Unord2`-compatible, so two disjoint foci are either

* both effect-free (`Disjoint`, as before), or
* one of them is *inert* (`DisjointInert`): it lies inside an inert sibling
  operand, and inert expressions are closed under context positions
  (`inertK_of_context`).

The classification `classify2` refines `InertDebt.classify0` (positions
without any well-formedness hypothesis) with the `Unord2` information at the
separating node (`disjoint_unord2`): the two foci are themselves
`Unord2`-compatible.

*Effect uniqueness* (`effect_unique2`) becomes: when a non-effect-free
redex is enabled, any other position is the redex itself, an immediately
safe non-reducible position, or an inert subterm at a disjoint position.

Finally, a non-effect-free subterm `a` of `C a` forces every sibling met
along `C` at an unordered node to be inert (`InertCtx`,
`noUnseqR2_context_iff`).  In particular `C` is a Cstrategy `Leftcontext`
(`leftcontext_of_R2`), its siblings being inert and hence `Simple`.

The file also provides the transport of `NoUnseqR2` along contexts
(`noUnseqR2_of_context`, `noUnseqR2_context_replace` and corollaries).
-/

namespace SafeCompCert
namespace CsemPositionsR2

open CompCert
open VerifierWF
open CsemPositions
open InertDebt (Disjoint0 Class0 classify0)
open UnorderedR2
open InertSem (inertK_noUnseqR2 inert_noUnseqR2)

variable {B : BoundPred}

/-! ## Inert expressions under contexts -/

/-- A context position of an inert expression holds an inert expression
(`InertSem.inertK_context_closed`, in context-first form). -/
theorem inertK_of_context {k K : Kind} {C : Expr → Expr} {a : Expr}
    (hC : Context k K C) (h : InertK B K (C a)) : InertK B k a :=
  InertSem.inertK_context_closed h hC rfl

theorem not_effectFree_of_context {k K : Kind} {C : Expr → Expr} {a : Expr}
    (hC : Context k K C) (ha : ¬ EffectFree a) : ¬ EffectFree (C a) :=
  fun h => ha (PureCsem.effectFree_of_context hC a h)

theorem not_effectFree_of_contextlist {k : Kind} {C : Expr → Exprlist} {a : Expr}
    (hC : Contextlist k C) (ha : ¬ EffectFree a) : ¬ EffectFreeList (C a) :=
  fun h => ha (PureCsem.effectFree_of_contextlist hC a h)

/-! ## `Unord2` facts -/

theorem unord2_of_context {k₁ k₂ K₁ K₂ : Kind} {C₁ C₂ : Expr → Expr} {a₁ a₂ : Expr}
    (hC₁ : Context k₁ K₁ C₁) (hC₂ : Context k₂ K₂ C₂)
    (h : Unord2 B K₁ (C₁ a₁) K₂ (C₂ a₂)) : Unord2 B k₁ a₁ k₂ a₂ := by
  rcases h with ⟨f₁, f₂⟩ | h | h
  · exact .inl ⟨PureCsem.effectFree_of_context hC₁ _ f₁,
      PureCsem.effectFree_of_context hC₂ _ f₂⟩
  · exact .inr (.inl (inertK_of_context hC₁ h))
  · exact .inr (.inr (inertK_of_context hC₂ h))

/-- The partner of a non-effect-free operand is inert. -/
theorem inertK_of_unord2_left {k₁ k₂ : Kind} {e₁ e₂ : Expr}
    (h : Unord2 B k₁ e₁ k₂ e₂) (he : ¬ EffectFree e₁) : InertK B k₂ e₂ := by
  rcases h with ⟨f₁, -⟩ | h | h
  · exact absurd f₁ he
  · exact absurd (inertK_effectFree h) he
  · exact h

theorem inertK_of_unord2_right {k₁ k₂ : Kind} {e₁ e₂ : Expr}
    (h : Unord2 B k₁ e₁ k₂ e₂) (he : ¬ EffectFree e₂) : InertK B k₁ e₁ :=
  inertK_of_unord2_left (unord2_comm.mp h) he

theorem unord2_of_inertK_left {k₁ k₂ : Kind} {e₁ e₂ : Expr}
    (h : InertK B k₁ e₁) : Unord2 B k₁ e₁ k₂ e₂ := .inr (.inl h)

theorem unord2_of_inertK_right {k₁ k₂ : Kind} {e₁ e₂ : Expr}
    (h : InertK B k₂ e₂) : Unord2 B k₁ e₁ k₂ e₂ := .inr (.inr h)

theorem mem_rvOperands {x : Expr} {args : Exprlist} :
    (Kind.RV, x) ∈ rvOperands args ↔ x ∈ exprlistToList args := by
  simp [rvOperands]

/-- A list context selects one operand of the list. -/
theorem contextlist_mem {k : Kind} {L : Expr → Exprlist} (hL : Contextlist k L) (h : Expr) :
    ∃ C, Context k .RV C ∧ C h ∈ exprlistToList (L h) := by
  induction ContextPair.ListApplication.ofContextlist hL with
  | head C tail proof => exact ⟨C, proof, by simp [exprlistToList]⟩
  | tail head C proof ih =>
      obtain ⟨C', hC', hm⟩ := ih proof.toContextlist
      exact ⟨C', hC', by simp [exprlistToList, hm]⟩

/-! ## `NoUnseqR2` of a subterm -/

mutual

/-- The subterm selected by a context inherits `NoUnseqR2`. -/
theorem noUnseqR2_of_context {k K : Kind} {C : Expr → Expr} {a : Expr}
    (hC : Context k K C) (h : NoUnseqR2 B (C a)) : NoUnseqR2 B a := by
  induction hC using Context.rec
    (motive_2 := fun C _ => NoUnseqR2List B (C a) → NoUnseqR2 B a)
    <;> simp_all [NoUnseqR2, NoUnseqR2List]

/-- List-context counterpart of `noUnseqR2_of_context`. -/
theorem noUnseqR2_of_contextlist {k : Kind} {C : Expr → Exprlist} {a : Expr}
    (hC : Contextlist k C) (h : NoUnseqR2List B (C a)) : NoUnseqR2 B a := by
  induction hC using Contextlist.rec
    (motive_1 := fun _ C _ => NoUnseqR2 B (C a) → NoUnseqR2 B a)
    <;> simp_all [NoUnseqR2, NoUnseqR2List]

end

/-! ## Flattened classification -/

/-- Two foci at distinct positions of a two-hole context, one of them inert. -/
def DisjointInert (B : BoundPred) (tk k1 k2 : Kind) (C1 : Expr → Expr) (h1 : Expr)
    (C2 : Expr → Expr) (h2 : Expr) : Prop :=
  (InertK B k1 h1 ∨ InertK B k2 h2) ∧ Disjoint0 tk k1 k2 C1 h1 C2 h2

/-- R2 classification of two foci: nested either way, disjoint and both
effect-free (`CsemPositions.Disjoint`), or disjoint with one inert focus. -/
def Class2 (B : BoundPred) (tk k1 k2 : Kind) (C1 : Expr → Expr) (h1 : Expr)
    (C2 : Expr → Expr) (h2 : Expr) : Prop :=
  Nested k1 k2 C1 h1 C2 h2 ∨ Nested k2 k1 C2 h2 C1 h1 ∨
    Disjoint tk k1 k2 C1 h1 C2 h2 ∨ DisjointInert B tk k1 k2 C1 h1 C2 h2

theorem DisjointInert.symm {tk k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (h : DisjointInert B tk k1 k2 C1 h1 C2 h2) : DisjointInert B tk k2 k1 C2 h2 C1 h1 :=
  ⟨h.1.symm, h.2.symm⟩

theorem Class2.symm {tk k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (h : Class2 B tk k1 k2 C1 h1 C2 h2) : Class2 B tk k2 k1 C2 h2 C1 h1 := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))

theorem Class2.toClass0 {tk k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (h : Class2 B tk k1 k2 C1 h1 C2 h2) : Class0 tk k1 k2 C1 h1 C2 h2 := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h.2.2)
  · exact Or.inr (Or.inr h.2)

/-- In the disjoint cases the two foci are `Unord2`-compatible. -/
theorem Class2.unord2_of_disjoint {tk k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (h : Disjoint tk k1 k2 C1 h1 C2 h2 ∨ DisjointInert B tk k1 k2 C1 h1 C2 h2) :
    Unord2 B k1 h1 k2 h2 := by
  rcases h with ⟨f1, f2, -⟩ | ⟨h | h, -⟩
  · exact .inl ⟨f1, f2⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- Build the classification of two disjoint foci from their `Unord2`
compatibility. -/
theorem class2_of_disjoint0 {tk k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (hu : Unord2 B k1 h1 k2 h2) (hd : Disjoint0 tk k1 k2 C1 h1 C2 h2) :
    Class2 B tk k1 k2 C1 h1 C2 h2 := by
  rcases hu with ⟨f1, f2⟩ | h | h
  · exact Or.inr (Or.inr (Or.inl ⟨f1, f2, hd⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨.inl h, hd⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨.inr h, hd⟩))

theorem disjoint0_under {tk mk k1 k2 : Kind} {C1 C2 outer : Expr → Expr}
    {h1 h2 : Expr} (hout : Context mk tk outer) (h : Disjoint0 mk k1 k2 C1 h1 C2 h2) :
    Disjoint0 tk k1 k2 (fun x => outer (C1 x)) h1 (fun x => outer (C2 x)) h2 := by
  obtain ⟨D, e1, e2, c1, c2⟩ := h
  exact ⟨fun x y => outer (D x y), fun x => by simp [e1], fun y => by simp [e2],
    fun y => Cstrategy.Context.compose hout (c1 y),
    fun x => Cstrategy.Context.compose hout (c2 x)⟩

theorem Class2.under {tk mk k1 k2 : Kind} {C1 C2 outer : Expr → Expr}
    {h1 h2 : Expr} (hout : Context mk tk outer)
    (h : Class2 B mk k1 k2 C1 h1 C2 h2) :
    Class2 B tk k1 k2 (fun x => outer (C1 x)) h1 (fun x => outer (C2 x)) h2 := by
  rcases h with ⟨i, hi, e, hc⟩ | ⟨i, hi, e, hc⟩ | ⟨f1, f2, hd⟩ | ⟨hin, hd⟩
  · exact Or.inl ⟨i, hi, e, fun x => by simp [hc]⟩
  · exact Or.inr (Or.inl ⟨i, hi, e, fun x => by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨f1, f2, disjoint0_under hout hd⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hin, disjoint0_under hout hd⟩))

/-! ## The `Unord2` information at the separating node -/

/-- Two distinct positions of an operand list are `Unord2`-compatible. -/
theorem disjointList_unord2 {k1 k2 : Kind} {L R : Expr → Exprlist} {h1 h2 : Expr}
    (h : @ContextPair.DisjointListApplications k1 k2 L h1 R h2)
    (hu : UnordArgs B (rvOperands (L h1))) : Unord2 B k1 h1 k2 h2 := by
  induction h with
  | @headTail Lc Rc _ _ lp rp =>
      obtain ⟨C', hC', hm⟩ := contextlist_mem rp.toContextlist _
      exact unord2_of_context lp hC' (hu.1 _ (mem_rvOperands.mpr hm))
  | @tailHead Lc Rc _ _ lp rp =>
      obtain ⟨C', hC', hm⟩ := contextlist_mem lp.toContextlist _
      exact unord2_comm.mp (unord2_of_context rp hC' (hu.1 _ (mem_rvOperands.mpr hm)))
  | inTail head rest ih => exact ih hu.2

/-- Two foci separated at an unordered node are `Unord2`-compatible. -/
theorem disjoint_unord2 {k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (h : @ContextPair.DisjointApplications k1 k2 C1 h1 C2 h2)
    (hgood : NoUnseqR2 B (C1 h1)) : Unord2 B k1 h1 k2 h2 := by
  cases h with
  | binop op ty lp rp => exact unord2_of_context lp rp hgood.1
  | assign ty lp rp => exact unord2_of_context lp rp hgood.1
  | assignop op rty ty lp rp => exact unord2_of_context lp rp hgood.1
  | callCalleeArgs ty cp ap =>
      obtain ⟨C', hC', hm⟩ := contextlist_mem ap.toContextlist _
      exact unord2_of_context cp hC' (hgood.1.1 _ (mem_rvOperands.mpr hm))
  | callArgs callee ty positions => exact disjointList_unord2 positions hgood.1.2
  | builtinArgs ef tys ty positions => exact disjointList_unord2 positions hgood.1

theorem shape_class2 {tk k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (h : @ContextPair.Shape tk k1 k2 C1 h1 C2 h2) (hgood : NoUnseqR2 B (C1 h1)) :
    Class2 B tk k1 k2 C1 h1 C2 h2 := by
  induction h with
  | same C hole proof => exact Or.inl ⟨fun x => x, .ctx_top _, rfl, fun _ => rfl⟩
  | leftNested outer inner hole _ ip => exact Or.inl ⟨inner, ip, rfl, fun _ => rfl⟩
  | rightNested outer inner hole _ ip => exact Or.inr (Or.inl ⟨inner, ip, rfl, fun _ => rfl⟩)
  | disjoint positions =>
      exact class2_of_disjoint0 (disjoint_unord2 positions hgood)
        (InertDebt.disjoint_class0 positions)
  | under op _ ih => exact (ih (noUnseqR2_of_context op hgood)).under op
  | swap inner ih => exact (ih (by rw [inner.plug_eq]; exact hgood)).symm

/-- **R2 classification** of two decompositions of one `NoUnseqR2`
expression. -/
theorem classify2 {tk k1 k2 : Kind} {C1 C2 : Expr → Expr} {h1 h2 : Expr}
    (p1 : Context k1 tk C1) (p2 : Context k2 tk C2) (heq : C1 h1 = C2 h2)
    (hgood : NoUnseqR2 B (C1 h1)) : Class2 B tk k1 k2 C1 h1 C2 h2 :=
  shape_class2 (ContextPair.classify_context_application p1 p2 h1 h2 heq) hgood

/-! ## Effect uniqueness -/

/-- **Effect uniqueness (R2).**  Let `a` be an enabled, non-effect-free
redex at `C`.  Any other decomposition `C' a'` of the same expression is the
redex itself, an immediately safe non-reducible position, or an inert
subterm at a position disjoint from `a` (it lies inside an inert sibling
operand). -/
theorem effect_unique2 {S : ExtSpec} {ge : CGenv} {env : CEnv} {m : Mem}
    {K K' : Kind} {C C' : Expr → Expr} {a a' : Expr}
    (hC : Context K .RV C) (hC' : Context K' .RV C')
    (hgood : NoUnseqR2 B (C a))
    (hred : HasRed S ge env m K a) (heff : ¬ EffectFree a)
    (heq : C' a' = C a) :
    (K' = K ∧ a' = a ∧ ∀ x, C' x = C x) ∨
      (ImmSafe S ge env K' a' m ∧ ¬ HasRed S ge env m K' a') ∨
      (InertK B K' a' ∧ Disjoint0 .RV K K' C a C' a') := by
  rcases classify2 hC hC' heq.symm hgood with
    ⟨i, hi, rfl, hc⟩ | ⟨i, hi, rfl, hc⟩ | ⟨f1, -⟩ | ⟨hin | hin, hd⟩
  · by_cases hh : HasRed S ge env m K' (i a)
    · rcases inside_ready hi (hasRed_childrenReady hh) with ⟨rfl, hid⟩ | hr
      · exact Or.inl ⟨rfl, hid a, fun x => by rw [hc, hid]⟩
      · exact absurd hred (ready_not_hasRed hr)
    · exact Or.inr (Or.inl ⟨context_immSafe hi hred, hh⟩)
  · rcases inside_ready hi (hasRed_childrenReady hred) with ⟨rfl, hid⟩ | hr
    · exact Or.inl ⟨rfl, (hid a').symm, fun x => by rw [hc, hid]⟩
    · exact Or.inr (Or.inl ⟨ready_immSafe hr, ready_not_hasRed hr⟩)
  · exact absurd f1 heff
  · exact absurd (inertK_effectFree hin) heff
  · exact Or.inr (Or.inr ⟨hin, hd⟩)

/-! ## Contexts around a non-effect-free subterm -/

/-- All expressions of a list are inert r-values. -/
def InertList (B : BoundPred) (el : Exprlist) : Prop :=
  ∀ e ∈ exprlistToList el, Inert B e

mutual

/-- A context all of whose siblings at unordered nodes are inert (with the
operand kind: the left sibling of an assignment is an inert l-value), and
whose sequenced siblings (`&&`, `||`, `?:` branches, `,` right operand)
satisfy `NoUnseqR2`.  It does not cross `Epostincr`, whose operand must be
effect-free.  These are
exactly the contexts around a non-effect-free subterm of a `NoUnseqR2`
expression (`noUnseqR2_context_iff`). -/
inductive InertCtx (B : BoundPred) : Kind → Kind → (Expr → Expr) → Prop where
  | top (k : Kind) : InertCtx B k k (fun x => x)
  | deref (k : Kind) (C : Expr → Expr) (ty : CType) :
      InertCtx B k .RV C → InertCtx B k .LV (fun x => .Ederef (C x) ty)
  | field (k : Kind) (C : Expr → Expr) (f : Ident) (ty : CType) :
      InertCtx B k .RV C → InertCtx B k .LV (fun x => .Efield (C x) f ty)
  | rvalof (k : Kind) (C : Expr → Expr) (ty : CType) :
      InertCtx B k .LV C → InertCtx B k .RV (fun x => .Evalof (C x) ty)
  | addrof (k : Kind) (C : Expr → Expr) (ty : CType) :
      InertCtx B k .LV C → InertCtx B k .RV (fun x => .Eaddrof (C x) ty)
  | unop (k : Kind) (C : Expr → Expr) (op : UnaryOperation) (ty : CType) :
      InertCtx B k .RV C → InertCtx B k .RV (fun x => .Eunop op (C x) ty)
  | binop_left (k : Kind) (C : Expr → Expr) (op : BinaryOperation) (e2 : Expr)
      (ty : CType) : Inert B e2 →
      InertCtx B k .RV C → InertCtx B k .RV (fun x => .Ebinop op (C x) e2 ty)
  | binop_right (k : Kind) (C : Expr → Expr) (op : BinaryOperation) (e1 : Expr)
      (ty : CType) : Inert B e1 →
      InertCtx B k .RV C → InertCtx B k .RV (fun x => .Ebinop op e1 (C x) ty)
  | cast (k : Kind) (C : Expr → Expr) (ty : CType) :
      InertCtx B k .RV C → InertCtx B k .RV (fun x => .Ecast (C x) ty)
  | seqand (k : Kind) (C : Expr → Expr) (r2 : Expr) (ty : CType) : NoUnseqR2 B r2 →
      InertCtx B k .RV C → InertCtx B k .RV (fun x => .Eseqand (C x) r2 ty)
  | seqor (k : Kind) (C : Expr → Expr) (r2 : Expr) (ty : CType) : NoUnseqR2 B r2 →
      InertCtx B k .RV C → InertCtx B k .RV (fun x => .Eseqor (C x) r2 ty)
  | condition (k : Kind) (C : Expr → Expr) (r2 r3 : Expr) (ty : CType) :
      NoUnseqR2 B r2 → NoUnseqR2 B r3 → InertCtx B k .RV C → InertCtx B k .RV (fun x => .Econdition (C x) r2 r3 ty)
  | assign_left (k : Kind) (C : Expr → Expr) (e2 : Expr) (ty : CType) : Inert B e2 →
      InertCtx B k .LV C → InertCtx B k .RV (fun x => .Eassign (C x) e2 ty)
  | assign_right (k : Kind) (C : Expr → Expr) (e1 : Expr) (ty : CType) : InertL B e1 →
      InertCtx B k .RV C → InertCtx B k .RV (fun x => .Eassign e1 (C x) ty)
  | assignop_left (k : Kind) (C : Expr → Expr) (op : BinaryOperation) (e2 : Expr)
      (tyres ty : CType) : Inert B e2 →
      InertCtx B k .LV C → InertCtx B k .RV (fun x => .Eassignop op (C x) e2 tyres ty)
  | assignop_right (k : Kind) (C : Expr → Expr) (op : BinaryOperation) (e1 : Expr)
      (tyres ty : CType) : InertL B e1 →
      InertCtx B k .RV C → InertCtx B k .RV (fun x => .Eassignop op e1 (C x) tyres ty)
  | call_left (k : Kind) (C : Expr → Expr) (el : Exprlist) (ty : CType) : InertList B el →
      InertCtx B k .RV C → InertCtx B k .RV (fun x => .Ecall (C x) el ty)
  | call_right (k : Kind) (C : Expr → Exprlist) (e1 : Expr) (ty : CType) : Inert B e1 →
      InertCtxList B k C → InertCtx B k .RV (fun x => .Ecall e1 (C x) ty)
  | builtin (k : Kind) (C : Expr → Exprlist) (ef : ExternalFunction)
      (tyargs : List CType) (ty : CType) :
      InertCtxList B k C → InertCtx B k .RV (fun x => .Ebuiltin ef tyargs (C x) ty)
  | comma (k : Kind) (C : Expr → Expr) (e2 : Expr) (ty : CType) : NoUnseqR2 B e2 →
      InertCtx B k .RV C → InertCtx B k .RV (fun x => .Ecomma (C x) e2 ty)
  | paren (k : Kind) (C : Expr → Expr) (tycast ty : CType) :
      InertCtx B k .RV C → InertCtx B k .RV (fun x => .Eparen (C x) tycast ty)

/-- List counterpart of `InertCtx`: all other arguments are inert. -/
inductive InertCtxList (B : BoundPred) : Kind → (Expr → Exprlist) → Prop where
  | head (k : Kind) (C : Expr → Expr) (el : Exprlist) : InertList B el →
      InertCtx B k .RV C → InertCtxList B k (fun x => .Econs (C x) el)
  | tail (k : Kind) (C : Expr → Exprlist) (e1 : Expr) : Inert B e1 →
      InertCtxList B k C → InertCtxList B k (fun x => .Econs e1 (C x))

end

mutual

theorem InertCtx.toContext {k K : Kind} {C : Expr → Expr} (h : InertCtx B k K C) :
    Context k K C := by
  induction h using InertCtx.rec (motive_2 := fun C _ => Contextlist k C) <;>
    constructor <;> assumption

theorem InertCtxList.toContextlist {k : Kind} {C : Expr → Exprlist}
    (h : InertCtxList B k C) : Contextlist k C := by
  induction h using InertCtxList.rec (motive_1 := fun K C _ => Context k K C) <;>
    constructor <;> assumption

end

mutual

/-- Inert siblings are `Simple`, so an `InertCtx` is a Cstrategy
`Leftcontext`. -/
theorem InertCtx.toLeftcontext {k K : Kind} {C : Expr → Expr} (h : InertCtx B k K C) :
    Cstrategy.Leftcontext k K C := by
  induction h using InertCtx.rec (motive_2 := fun C _ => Cstrategy.Leftcontextlist k C) with
  | binop_right _ _ _ _ he _ ih => exact .lctx_binop_right _ _ _ _ _ (inert_simple he) ih
  | assign_right _ _ _ he _ ih => exact .lctx_assign_right _ _ _ _ (inertL_simple he) ih
  | assignop_right _ _ _ _ _ he _ ih =>
      exact .lctx_assignop_right _ _ _ _ _ _ (inertL_simple he) ih
  | call_right _ _ _ he _ ih => exact .lctx_call_right _ _ _ _ (inert_simple he) ih
  | tail _ _ he _ ih => exact .lctx_list_tail _ _ _ (inert_simple he) ih
  | _ => constructor <;> assumption

theorem InertCtxList.toLeftcontextlist {k : Kind} {C : Expr → Exprlist}
    (h : InertCtxList B k C) : Cstrategy.Leftcontextlist k C := by
  induction h using InertCtxList.rec
    (motive_1 := fun K C _ => Cstrategy.Leftcontext k K C) with
  | binop_right _ _ _ _ he _ ih => exact .lctx_binop_right _ _ _ _ _ (inert_simple he) ih
  | assign_right _ _ _ he _ ih => exact .lctx_assign_right _ _ _ _ (inertL_simple he) ih
  | assignop_right _ _ _ _ _ he _ ih =>
      exact .lctx_assignop_right _ _ _ _ _ _ (inertL_simple he) ih
  | call_right _ _ _ he _ ih => exact .lctx_call_right _ _ _ _ (inert_simple he) ih
  | tail _ _ he _ ih => exact .lctx_list_tail _ _ _ (inert_simple he) ih
  | _ => constructor <;> assumption

end

/-! ## Characterisation of the contexts around a non-effect-free subterm -/

theorem inertList_cons {e : Expr} {el : Exprlist} (h : InertList B (.Econs e el)) :
    Inert B e ∧ InertList B el :=
  ⟨h e (by simp [exprlistToList]), fun x hx => h x (by simp [exprlistToList, hx])⟩

theorem inertList_noUnseqR2List {el : Exprlist} (h : InertList B el) : NoUnseqR2List B el := by
  induction el using Exprlist.rec (motive_1 := fun _ => True) with
  | Enil => trivial
  | Econs e es _ ih =>
      obtain ⟨he, hes⟩ := inertList_cons h
      exact ⟨inert_noUnseqR2 he, ih hes⟩
  | _ => trivial

theorem inertList_rvOperands {el : Exprlist} (h : InertList B el) :
    ∀ p ∈ rvOperands el, InertK B p.1 p.2 := by
  intro p hp
  simp only [rvOperands, List.mem_map] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  exact h x hx

theorem unordArgs_of_inertK {ops : List (Kind × Expr)}
    (h : ∀ p ∈ ops, InertK B p.1 p.2) : UnordArgs B ops := by
  induction ops with
  | nil => trivial
  | cons op rest ih =>
      obtain ⟨k, e⟩ := op
      exact ⟨fun _ _ => unord2_of_inertK_left (h _ (List.mem_cons_self ..)),
        ih fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

theorem inertList_of_unordArgs {k : Kind} {x : Expr} {el : Exprlist}
    (h : ∀ p ∈ rvOperands el, Unord2 B k x p.1 p.2) (hx : ¬ EffectFree x) :
    InertList B el :=
  fun _ he => inertK_of_unord2_left (k₂ := .RV) (h _ (mem_rvOperands.mpr he)) hx

mutual

/-- Plugging a `NoUnseqR2` term into an `InertCtx` yields a `NoUnseqR2`
term. -/
theorem noUnseqR2_of_inertCtx {k K : Kind} {C : Expr → Expr} {a : Expr}
    (hC : InertCtx B k K C) (ha : NoUnseqR2 B a) : NoUnseqR2 B (C a) := by
  induction hC using InertCtx.rec
    (motive_2 := fun C _ => NoUnseqR2List B (C a) ∧ UnordArgs B (rvOperands (C a))) with
  | top => exact ha
  | binop_left _ _ _ _ he _ ih => exact ⟨unord2_of_inertK_right he, ih, inert_noUnseqR2 he⟩
  | binop_right _ _ _ _ he _ ih => exact ⟨unord2_of_inertK_left he, inert_noUnseqR2 he, ih⟩
  | assign_left _ _ _ he _ ih => exact ⟨unord2_of_inertK_right he, ih, inert_noUnseqR2 he⟩
  | assign_right _ _ _ he _ ih =>
      exact ⟨unord2_of_inertK_left he, inertK_noUnseqR2 (K := .LV) he, ih⟩
  | assignop_left _ _ _ _ _ he _ ih =>
      exact ⟨unord2_of_inertK_right he, ih, inert_noUnseqR2 he⟩
  | assignop_right _ _ _ _ _ he _ ih =>
      exact ⟨unord2_of_inertK_left he, inertK_noUnseqR2 (K := .LV) he, ih⟩
  | call_left _ el _ he _ ih =>
      exact ⟨⟨fun p hp => unord2_of_inertK_right (inertList_rvOperands he p hp),
        unordArgs_of_inertK (inertList_rvOperands he)⟩, ih, inertList_noUnseqR2List he⟩
  | call_right _ _ _ he _ ih =>
      exact ⟨⟨fun _ _ => unord2_of_inertK_left he, ih.2⟩, inert_noUnseqR2 he, ih.1⟩
  | builtin _ _ _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | head _ el he _ ih =>
      exact ⟨⟨ih, inertList_noUnseqR2List he⟩,
        fun p hp => unord2_of_inertK_right (inertList_rvOperands he p hp),
        unordArgs_of_inertK (inertList_rvOperands he)⟩
  | tail _ _ he _ ih =>
      exact ⟨⟨inert_noUnseqR2 he, ih.1⟩, fun _ _ => unord2_of_inertK_left he, ih.2⟩
  | _ => simp_all [NoUnseqR2]

theorem noUnseqR2List_of_inertCtxList {k : Kind} {C : Expr → Exprlist} {a : Expr}
    (hC : InertCtxList B k C) (ha : NoUnseqR2 B a) :
    NoUnseqR2List B (C a) ∧ UnordArgs B (rvOperands (C a)) := by
  induction hC using InertCtxList.rec
    (motive_1 := fun _ C _ => NoUnseqR2 B (C a)) with
  | top => exact ha
  | binop_left _ _ _ _ he _ ih => exact ⟨unord2_of_inertK_right he, ih, inert_noUnseqR2 he⟩
  | binop_right _ _ _ _ he _ ih => exact ⟨unord2_of_inertK_left he, inert_noUnseqR2 he, ih⟩
  | assign_left _ _ _ he _ ih => exact ⟨unord2_of_inertK_right he, ih, inert_noUnseqR2 he⟩
  | assign_right _ _ _ he _ ih =>
      exact ⟨unord2_of_inertK_left he, inertK_noUnseqR2 (K := .LV) he, ih⟩
  | assignop_left _ _ _ _ _ he _ ih =>
      exact ⟨unord2_of_inertK_right he, ih, inert_noUnseqR2 he⟩
  | assignop_right _ _ _ _ _ he _ ih =>
      exact ⟨unord2_of_inertK_left he, inertK_noUnseqR2 (K := .LV) he, ih⟩
  | call_left _ el _ he _ ih =>
      exact ⟨⟨fun p hp => unord2_of_inertK_right (inertList_rvOperands he p hp),
        unordArgs_of_inertK (inertList_rvOperands he)⟩, ih, inertList_noUnseqR2List he⟩
  | call_right _ _ _ he _ ih =>
      exact ⟨⟨fun _ _ => unord2_of_inertK_left he, ih.2⟩, inert_noUnseqR2 he, ih.1⟩
  | builtin _ _ _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | head _ el he _ ih =>
      exact ⟨⟨ih, inertList_noUnseqR2List he⟩,
        fun p hp => unord2_of_inertK_right (inertList_rvOperands he p hp),
        unordArgs_of_inertK (inertList_rvOperands he)⟩
  | tail _ _ he _ ih =>
      exact ⟨⟨inert_noUnseqR2 he, ih.1⟩, fun _ _ => unord2_of_inertK_left he, ih.2⟩
  | _ => simp_all [NoUnseqR2]

end

mutual

/-- Around a non-effect-free subterm of a `NoUnseqR2` expression, every
sibling met at an unordered node is inert. -/
theorem inertCtx_of_noUnseqR2 {k K : Kind} {C : Expr → Expr} {a : Expr}
    (hC : Context k K C) (h : NoUnseqR2 B (C a)) (ha : ¬ EffectFree a) :
    InertCtx B k K C := by
  induction hC using Context.rec
    (motive_2 := fun C _ => NoUnseqR2List B (C a) → UnordArgs B (rvOperands (C a)) →
      InertCtxList B k C) with
  | ctx_top => exact .top _
  | ctx_binop_left C _ _ _ hC ih =>
      exact .binop_left _ _ _ _ _ (inertK_of_unord2_left h.1 (not_effectFree_of_context hC ha))
        (ih h.2.1)
  | ctx_binop_right C _ _ _ hC ih =>
      exact .binop_right _ _ _ _ _
        (inertK_of_unord2_right h.1 (not_effectFree_of_context hC ha)) (ih h.2.2)
  | ctx_assign_left C _ _ hC ih =>
      exact .assign_left _ _ _ _ (inertK_of_unord2_left h.1 (not_effectFree_of_context hC ha))
        (ih h.2.1)
  | ctx_assign_right C _ _ hC ih =>
      exact .assign_right _ _ _ _
        (inertK_of_unord2_right h.1 (not_effectFree_of_context hC ha)) (ih h.2.2)
  | ctx_assignop_left C _ _ _ _ hC ih =>
      exact .assignop_left _ _ _ _ _ _
        (inertK_of_unord2_left h.1 (not_effectFree_of_context hC ha)) (ih h.2.1)
  | ctx_assignop_right C _ _ _ _ hC ih =>
      exact .assignop_right _ _ _ _ _ _
        (inertK_of_unord2_right h.1 (not_effectFree_of_context hC ha)) (ih h.2.2)
  | ctx_postincr C _ _ hC _ => exact absurd h.1 (not_effectFree_of_context hC ha)
  | ctx_call_left C _ _ hC ih =>
      exact .call_left _ _ _ _
        (inertList_of_unordArgs h.1.1 (not_effectFree_of_context hC ha)) (ih h.2.1)
  | ctx_call_right C _ _ hC ih =>
      obtain ⟨C', hC', hm⟩ := contextlist_mem hC a
      exact .call_right _ _ _ _
        (inertK_of_unord2_right (k₁ := .RV) (h.1.1 _ (mem_rvOperands.mpr hm))
          (not_effectFree_of_context hC' ha))
        (ih h.2.2 h.1.2)
  | ctx_builtin C _ _ _ _ ih => exact .builtin _ _ _ _ _ (ih h.2 h.1)
  | ctx_list_head C _ hC ih =>
      rename_i hn hu
      exact .head _ _ _ (inertList_of_unordArgs hu.1 (not_effectFree_of_context hC ha))
        (ih hn.1)
  | ctx_list_tail C _ hC ih =>
      rename_i hn hu
      obtain ⟨C', hC', hm⟩ := contextlist_mem hC a
      exact .tail _ _ _
        (inertK_of_unord2_right (k₁ := .RV) (hu.1 _ (mem_rvOperands.mpr hm))
          (not_effectFree_of_context hC' ha))
        (ih hn.2 hu.2)
  | ctx_deref _ _ _ ih => exact .deref _ _ _ (ih h)
  | ctx_field _ _ _ _ ih => exact .field _ _ _ _ (ih h)
  | ctx_rvalof _ _ _ ih => exact .rvalof _ _ _ (ih h)
  | ctx_addrof _ _ _ ih => exact .addrof _ _ _ (ih h)
  | ctx_unop _ _ _ _ ih => exact .unop _ _ _ _ (ih h)
  | ctx_cast _ _ _ ih => exact .cast _ _ _ (ih h)
  | ctx_seqand _ _ _ _ ih => exact .seqand _ _ _ _ h.2 (ih h.1)
  | ctx_seqor _ _ _ _ ih => exact .seqor _ _ _ _ h.2 (ih h.1)
  | ctx_condition _ _ _ _ _ ih => exact .condition _ _ _ _ _ h.2.1 h.2.2 (ih h.1)
  | ctx_comma _ _ _ _ ih => exact .comma _ _ _ _ h.2 (ih h.1)
  | ctx_paren _ _ _ _ ih => exact .paren _ _ _ _ (ih h)

end

/-- **Characterisation.**  For a non-effect-free `a`, `C a` satisfies
`NoUnseqR2` iff `a` does and every sibling met along `C` at an unordered
node is inert. -/
theorem noUnseqR2_context_iff {k K : Kind} {C : Expr → Expr} {a : Expr}
    (hC : Context k K C) (ha : ¬ EffectFree a) :
    NoUnseqR2 B (C a) ↔ InertCtx B k K C ∧ NoUnseqR2 B a :=
  ⟨fun h => ⟨inertCtx_of_noUnseqR2 hC h ha, noUnseqR2_of_context hC h⟩,
    fun h => noUnseqR2_of_inertCtx h.1 h.2⟩

/-- **Left context.**  The context around a non-effect-free subterm of a
`NoUnseqR2` expression is a Cstrategy `Leftcontext`: all its left siblings
at unordered nodes are inert, hence `Simple`.  (No hypothesis on the left
siblings is needed: `NoUnseqR2` forces them to be inert.) -/
theorem leftcontext_of_R2 {k K : Kind} {C : Expr → Expr} {a : Expr}
    (h : NoUnseqR2 B (C a)) (ha : ¬ EffectFree a) (hC : Context k K C) :
    Cstrategy.Leftcontext k K C :=
  (inertCtx_of_noUnseqR2 hC h ha).toLeftcontext

/-! ## Replacing the subterm at a context position -/

theorem effectFree_context_replace {k K : Kind} {C : Expr → Expr} {before after : Expr}
    (hC : Context k K C) (h : EffectFree before → EffectFree after) :
    EffectFree (C before) → EffectFree (C after) := by
  induction hC using Context.rec
    (motive_2 := fun C _ => EffectFreeList (C before) → EffectFreeList (C after))
    <;> simp_all [EffectFree, EffectFreeList, effectFreeExpr, effectFreeExprlist]

/-- Substitution in an inert expression; the type side condition is only
needed for an l-value hole (below `Evalof`). -/
theorem inertK_subst2 {k K : Kind} {C : Expr → Expr} {r r' : Expr}
    (ha : InertK B K (C r)) (hC : Context k K C) (hr' : InertK B k r')
    (hty : k = .LV → r'.typeof = r.typeof) : InertK B K (C r') := by
  cases k with
  | LV => exact InertSem.inertK_subst ha hC hr' (hty rfl)
  | RV =>
      cases K with
      | LV => obtain ⟨h, -⟩ := InertSem.inertL_ctx (B := B) ha hC rfl; cases h
      | RV =>
          rcases InertSem.inert_ctx (B := B) ha hC rfl with ⟨-, -, hid⟩ | ⟨h, -⟩
          · rw [hid]; exact hr'
          · cases h

/-- The hypotheses on the replaced subterm of `noUnseqR2_context_replace`. -/
structure ReplaceOK (B : BoundPred) (k : Kind) (before after : Expr) : Prop where
  pure : EffectFree before → EffectFree after
  inert : InertK B k before → InertK B k after
  typeof : InertK B k before → k = .LV → after.typeof = before.typeof

theorem unord2_replace_left {k K₁ k₂ : Kind} {C : Expr → Expr} {before after e₂ : Expr}
    (hC : Context k K₁ C) (hr : ReplaceOK B k before after)
    (h : Unord2 B K₁ (C before) k₂ e₂) : Unord2 B K₁ (C after) k₂ e₂ := by
  rcases h with ⟨f₁, f₂⟩ | h | h
  · exact .inl ⟨effectFree_context_replace hC hr.pure f₁, f₂⟩
  · have hb := inertK_of_context hC h
    exact .inr (.inl (inertK_subst2 h hC (hr.inert hb) (hr.typeof hb)))
  · exact .inr (.inr h)

theorem unord2_replace_right {k k₁ K₂ : Kind} {C : Expr → Expr} {before after e₁ : Expr}
    (hC : Context k K₂ C) (hr : ReplaceOK B k before after)
    (h : Unord2 B k₁ e₁ K₂ (C before)) : Unord2 B k₁ e₁ K₂ (C after) :=
  unord2_comm.mp (unord2_replace_left hC hr (unord2_comm.mp h))

/-- **Replacement.**  Replacing the subterm at a context position by a
`NoUnseqR2` term that is effect-free / inert (of the same type, for an
l-value hole) whenever the original one is keeps `NoUnseqR2`. -/
theorem noUnseqR2_context_replace' {k K : Kind} {C : Expr → Expr} {before after : Expr}
    (hC : Context k K C) (hr : ReplaceOK B k before after) (hafter : NoUnseqR2 B after) :
    NoUnseqR2 B (C before) → NoUnseqR2 B (C after) := by
  induction hC using Context.rec
    (motive_2 := fun C _ =>
      (NoUnseqR2List B (C before) → NoUnseqR2List B (C after)) ∧
      (UnordArgs B (rvOperands (C before)) → UnordArgs B (rvOperands (C after))) ∧
      (∀ k₂ e₂, (∀ p ∈ rvOperands (C before), Unord2 B k₂ e₂ p.1 p.2) →
        ∀ p ∈ rvOperands (C after), Unord2 B k₂ e₂ p.1 p.2)) with
  | ctx_top => exact fun _ => hafter
  | ctx_binop_left C _ _ _ hC ih =>
      exact fun h => ⟨unord2_replace_left hC hr h.1, ih h.2.1, h.2.2⟩
  | ctx_binop_right C _ _ _ hC ih =>
      exact fun h => ⟨unord2_replace_right hC hr h.1, h.2.1, ih h.2.2⟩
  | ctx_assign_left C _ _ hC ih =>
      exact fun h => ⟨unord2_replace_left hC hr h.1, ih h.2.1, h.2.2⟩
  | ctx_assign_right C _ _ hC ih =>
      exact fun h => ⟨unord2_replace_right hC hr h.1, h.2.1, ih h.2.2⟩
  | ctx_assignop_left C _ _ _ _ hC ih =>
      exact fun h => ⟨unord2_replace_left hC hr h.1, ih h.2.1, h.2.2⟩
  | ctx_assignop_right C _ _ _ _ hC ih =>
      exact fun h => ⟨unord2_replace_right hC hr h.1, h.2.1, ih h.2.2⟩
  | ctx_postincr C _ _ hC ih =>
      exact fun h => ⟨effectFree_context_replace hC hr.pure h.1, ih h.2⟩
  | ctx_call_left C _ _ hC ih =>
      exact fun h => ⟨⟨fun p hp => unord2_replace_left hC hr (h.1.1 p hp), h.1.2⟩,
        ih h.2.1, h.2.2⟩
  | ctx_call_right C _ _ _ ih =>
      exact fun h => ⟨⟨ih.2.2 _ _ h.1.1, ih.2.1 h.1.2⟩, h.2.1, ih.1 h.2.2⟩
  | ctx_builtin C _ _ _ _ ih => exact fun h => ⟨ih.2.1 h.1, ih.1 h.2⟩
  | ctx_list_head C el hC ih =>
      refine ⟨fun h => ⟨ih h.1, h.2⟩,
        fun h => ⟨fun p hp => unord2_replace_left hC hr (h.1 p hp), h.2⟩, ?_⟩
      intro k₂ e₂ h p hp
      simp only [rvOperands, exprlistToList, List.map_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact unord2_replace_right hC hr (h _ (List.mem_cons_self ..))
      · exact h p (List.mem_cons_of_mem _ hp)
  | ctx_list_tail C e1 _ ih =>
      refine ⟨fun h => ⟨h.1, ih.1 h.2⟩, fun h => ⟨ih.2.2 _ _ h.1, ih.2.1 h.2⟩, ?_⟩
      intro k₂ e₂ h p hp
      simp only [rvOperands, exprlistToList, List.map_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h _ (List.mem_cons_self ..)
      · exact ih.2.2 k₂ e₂ (fun q hq => h q (List.mem_cons_of_mem _ hq)) p hp
  | _ => simp_all [NoUnseqR2]

theorem noUnseqR2_context_replace {k K : Kind} {C : Expr → Expr} {before after : Expr}
    (hC : Context k K C) (hwhole : NoUnseqR2 B (C before)) (hafter : NoUnseqR2 B after)
    (hpure : EffectFree before → EffectFree after)
    (hinert : InertK B k before → InertK B k after ∧ (k = .LV → after.typeof = before.typeof)) :
    NoUnseqR2 B (C after) :=
  noUnseqR2_context_replace' hC
    ⟨hpure, fun h => (hinert h).1, fun h => (hinert h).2⟩ hafter hwhole

/-- Plugging a value into an r-value hole keeps `NoUnseqR2` (e.g. the
`Kcall` frame `C (Eval v ty)` after a call returns). -/
theorem noUnseqR2_context_val {K : Kind} {C : Expr → Expr} {a : Expr} {v : Val} {ty : CType}
    (hC : Context .RV K C) (h : NoUnseqR2 B (C a)) : NoUnseqR2 B (C (.Eval v ty)) :=
  noUnseqR2_context_replace hC h trivial (fun _ => rfl)
    (fun _ => ⟨Inert.val, fun h => nomatch h⟩)

/-- Plugging a location into an l-value hole keeps `NoUnseqR2`, provided
it is a full location of the same type whenever the hole held an inert
l-value (e.g. `Evar x ty ⟶ Eloc b 0 .Full ty`). -/
theorem noUnseqR2_context_loc {K : Kind} {C : Expr → Expr} {a : Expr} {b : Block}
    {o : Ptrofs} {bf : Bitfield} {ty : CType}
    (hC : Context .LV K C) (h : NoUnseqR2 B (C a))
    (hin : InertL B a → bf = .Full ∧ ty = a.typeof) :
    NoUnseqR2 B (C (.Eloc b o bf ty)) :=
  noUnseqR2_context_replace hC h trivial (fun _ => rfl) fun ha => by
    obtain ⟨rfl, rfl⟩ := hin ha
    exact ⟨InertL.loc, fun _ => rfl⟩

end CsemPositionsR2
end SafeCompCert
