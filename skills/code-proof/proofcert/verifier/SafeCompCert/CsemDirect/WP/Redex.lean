/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.Cstrategy

/-!
# `CsemWP`, part 2: redexes of the strategy and inversion of expression steps

The expression steps of `Cstrategy` reduce, in a left context `C` (`Cstrategy.Leftcontext`),
one of a few *head redexes* whose operands are simple (`HeadRedex`): `Evalof` of a volatile
l-value, `&&`, `||`, `?:`, `=`, `op=`, `++`/`--`, `,`, the internal `Eparen`, calls and
builtins.  A whole simple expression is evaluated in one step (`step_expr`).

* `simple_hole`: a hole of a left context in a simple expression is simple;
* `lctx_unique`: **unique decomposition**: `C a = C' a'` with two left contexts and two head
  redexes forces `a = a'` and `C = C'`;
* `HStep` (the head step of a redex in a context) and `step_ctx_inv`: every strategy step from
  `ExprState f (C a) k e m`, `a` a head redex, is the head step of `a` in `C`;
* `step_simple_inv`: from a simple non-value expression the only step is `step_expr`;
* `step_val_inv`: from a value, only statement steps (`Sstep`).

These inversions are what the WP rules of `WP/Steps.lean` and `WP/Eval.lean` need to handle every successor of an
expression state.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert
open CompCert.Cstrategy

/-! ## Holes of left contexts in simple expressions -/

theorem simple_hole_aux :
    (∀ {k1 k2 : Kind} {C : Expr → Expr}, Leftcontext k1 k2 C →
      ∀ a, Simple (C a) = true → Simple a = true) ∧
    (∀ {k : Kind} {C : Expr → Exprlist}, Leftcontextlist k C →
      ∀ a, SimpleList (C a) = true → Simple a = true) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Leftcontext.rec
      (motive_2 := fun C _ => ∀ a, SimpleList (C a) = true → Simple a = true) <;>
      (try intro a ha) <;> simp_all [Simple, SimpleList]
  · induction h using Leftcontextlist.rec
      (motive_1 := fun _ C _ => ∀ a, Simple (C a) = true → Simple a = true) <;>
      (try intro a ha) <;> simp_all [Simple, SimpleList]

theorem simple_hole {k1 k2 : Kind} {C : Expr → Expr} (h : Leftcontext k1 k2 C) {a : Expr}
    (ha : Simple (C a) = true) : Simple a = true :=
  simple_hole_aux.1 h a ha

theorem simple_hole_list {k : Kind} {C : Expr → Exprlist} (h : Leftcontextlist k C)
    {a : Expr} (ha : SimpleList (C a) = true) : Simple a = true :=
  simple_hole_aux.2 h a ha

/-! ## Head redexes -/

/-- The redexes of the context rules of `Cstrategy.Estep`, with simple operands. -/
def HeadRedex : Expr → Prop
  | .Evalof l _ => Simple l = true ∧ typeIsVolatile l.typeof = true
  | .Eseqand r1 _ _ | .Eseqor r1 _ _ | .Econdition r1 _ _ _ | .Ecomma r1 _ _ => Simple r1 = true
  | .Eassign l r _ | .Eassignop _ l r _ _ => Simple l = true ∧ Simple r = true
  | .Epostincr _ l _ => Simple l = true
  | .Eparen r _ _ => Simple r = true
  | .Ecall rf rargs _ => Simple rf = true ∧ SimpleList rargs = true
  | .Ebuiltin _ _ rargs _ => SimpleList rargs = true
  | _ => False

theorem headRedex_not_simple {a : Expr} (h : HeadRedex a) : Simple a = false := by
  cases a <;> simp_all [HeadRedex, Simple]

theorem headRedex_hole_absurd {k1 k2 : Kind} {C : Expr → Expr} (hC : Leftcontext k1 k2 C)
    {a : Expr} (ha : HeadRedex a) (hs : Simple (C a) = true) : False := by
  have := simple_hole hC hs
  rw [headRedex_not_simple ha] at this
  cases this

theorem headRedex_hole_absurd_list {k : Kind} {C : Expr → Exprlist}
    (hC : Leftcontextlist k C) {a : Expr} (ha : HeadRedex a) (hs : SimpleList (C a) = true) :
    False := by
  have := simple_hole_list hC hs
  rw [headRedex_not_simple ha] at this
  cases this

/-! ## Unique decomposition -/

/-- The motive of the unique-decomposition induction. -/
def UniqMotive (k K : Kind) (C : Expr → Expr) : Prop :=
  Leftcontext k K C → ∀ (C' : Expr → Expr) (a a' : Expr), Leftcontext k K C' → HeadRedex a →
    HeadRedex a' → C a = C' a' → a = a' ∧ C = C'

/-- The motive for argument lists. -/
def UniqMotiveList (k : Kind) (C : Expr → Exprlist) : Prop :=
  Leftcontextlist k C → ∀ (C' : Expr → Exprlist) (a a' : Expr), Leftcontextlist k C' →
    HeadRedex a → HeadRedex a' → C a = C' a' → a = a' ∧ C = C'

/-- A head redex is not of the form `C' a'` for a non-trivial left context `C'` and a head
redex `a'` (the hole would sit in a simple operand). -/
theorem headRedex_top {k K : Kind} {C' : Expr → Expr} (hC' : Leftcontext k K C') {a a' : Expr}
    (ha : HeadRedex a) (ha' : HeadRedex a') (he : a = C' a') : a = a' ∧ (fun x => x) = C' := by
  cases hC' with
  | lctx_top => exact ⟨he, rfl⟩
  | lctx_deref _ _ h | lctx_field _ _ _ h | lctx_addrof _ _ h
  | lctx_unop _ _ _ h | lctx_binop_left _ _ _ _ h | lctx_cast _ _ h =>
      subst he; simp [HeadRedex] at ha
  | lctx_binop_right _ _ _ _ _ h => subst he; simp [HeadRedex] at ha
  | lctx_rvalof _ _ h =>
      subst he; exact (headRedex_hole_absurd h ha' (by simp [HeadRedex] at ha; exact ha.1)).elim
  | lctx_seqand _ _ _ h | lctx_seqor _ _ _ h | lctx_condition _ _ _ _ h
  | lctx_comma _ _ _ h | lctx_paren _ _ _ h | lctx_postincr _ _ _ h =>
      subst he; exact (headRedex_hole_absurd h ha' (by simpa [HeadRedex] using ha)).elim
  | lctx_assign_left _ _ _ h | lctx_assignop_left _ _ _ _ _ h =>
      subst he; exact (headRedex_hole_absurd h ha' (by simp [HeadRedex] at ha; exact ha.1)).elim
  | lctx_assign_right _ _ _ _ h | lctx_assignop_right _ _ _ _ _ _ h =>
      subst he; exact (headRedex_hole_absurd h ha' (by simp [HeadRedex] at ha; exact ha.2)).elim
  | lctx_call_left _ _ _ h =>
      subst he; exact (headRedex_hole_absurd h ha' (by simp [HeadRedex] at ha; exact ha.1)).elim
  | lctx_call_right _ _ _ _ h =>
      subst he
      exact (headRedex_hole_absurd_list h ha' (by simp [HeadRedex] at ha; exact ha.2)).elim
  | lctx_builtin _ _ _ _ h =>
      subst he; exact (headRedex_hole_absurd_list h ha' (by simpa [HeadRedex] using ha)).elim

/-- Symmetric form of `headRedex_top`. -/
theorem headRedex_top' {k K : Kind} {C : Expr → Expr} (hC : Leftcontext k K C) {a a' : Expr}
    (ha : HeadRedex a) (ha' : HeadRedex a') (he : C a = a') : a = a' ∧ C = (fun x => x) := by
  obtain ⟨h1, h2⟩ := headRedex_top hC ha' ha he.symm
  exact ⟨h1.symm, h2.symm⟩

theorem uniq_lift {α : Type} {C₁ C₁' : Expr → α} {a a' : Expr} {F : α → Expr}
    (h : a = a' ∧ C₁ = C₁') : a = a' ∧ (fun x => F (C₁ x)) = (fun x => F (C₁' x)) := by
  obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem uniq_lift_list {C₁ C₁' : Expr → Exprlist} {a a' : Expr} {F : Exprlist → Expr}
    (h : a = a' ∧ C₁ = C₁') : a = a' ∧ (fun x => F (C₁ x)) = (fun x => F (C₁' x)) :=
  uniq_lift h

theorem uniq_lift_list' {C₁ C₁' : Expr → Expr} {a a' : Expr} {F : Expr → Exprlist}
    (h : a = a' ∧ C₁ = C₁') : a = a' ∧ (fun x => F (C₁ x)) = (fun x => F (C₁' x)) := by
  obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem uniq_lift_list'' {C₁ C₁' : Expr → Exprlist} {a a' : Expr} {F : Exprlist → Exprlist}
    (h : a = a' ∧ C₁ = C₁') : a = a' ∧ (fun x => F (C₁ x)) = (fun x => F (C₁' x)) := by
  obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- **Unique decomposition**, both statements by mutual induction. -/
theorem lctx_unique_aux {k : Kind} :
    (∀ {K : Kind} {C : Expr → Expr}, Leftcontext k K C → UniqMotive k K C) ∧
    (∀ {C : Expr → Exprlist}, Leftcontextlist k C → UniqMotiveList k C) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Leftcontext.rec (motive_2 := fun C _ => UniqMotiveList k C) with
    | lctx_top => intro _ C' a a' hC' ha ha' he; exact headRedex_top hC' ha ha' he
    | lctx_deref C₁ ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_deref C₁' ty' h₁' =>
          simp only [Expr.Ederef.injEq] at he
          obtain ⟨he₁, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_field C₁ fl ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_field C₁' fl' ty' h₁' =>
          simp only [Expr.Efield.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_rvalof C₁ ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_rvalof C₁' ty' h₁' =>
          simp only [Expr.Evalof.injEq] at he
          obtain ⟨he₁, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_addrof C₁ ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_addrof C₁' ty' h₁' =>
          simp only [Expr.Eaddrof.injEq] at he
          obtain ⟨he₁, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_cast C₁ ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_cast C₁' ty' h₁' =>
          simp only [Expr.Ecast.injEq] at he
          obtain ⟨he₁, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_seqand C₁ r2 ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_seqand C₁' r2' ty' h₁' =>
          simp only [Expr.Eseqand.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_seqor C₁ r2 ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_seqor C₁' r2' ty' h₁' =>
          simp only [Expr.Eseqor.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_condition C₁ r2 r3 ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_condition C₁' r2' r3' ty' h₁' =>
          simp only [Expr.Econdition.injEq] at he
          obtain ⟨he₁, rfl, rfl, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_comma C₁ r2 ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_comma C₁' r2' ty' h₁' =>
          simp only [Expr.Ecomma.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_paren C₁ tc ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_paren C₁' tc' ty' h₁' =>
          simp only [Expr.Eparen.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_unop C₁ op ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_unop C₁' op' ty' h₁' =>
          simp only [Expr.Eunop.injEq] at he
          obtain ⟨rfl, he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_postincr C₁ id ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_postincr C₁' id' ty' h₁' =>
          simp only [Expr.Epostincr.injEq] at he
          obtain ⟨rfl, he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_binop_left C₁ op e2 ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_binop_left C₁' op' e2' ty' h₁' =>
          simp only [Expr.Ebinop.injEq] at he
          obtain ⟨rfl, he₁, rfl, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_binop_right C₁' op' e1' ty' hs' h₁' =>
          simp only [Expr.Ebinop.injEq] at he
          exact (headRedex_hole_absurd h₁ ha (he.2.1 ▸ hs')).elim
      | _ => simp at he
    | lctx_binop_right C₁ op e1 ty hs h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_binop_right C₁' op' e1' ty' hs' h₁' =>
          simp only [Expr.Ebinop.injEq] at he
          obtain ⟨rfl, rfl, he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_binop_left C₁' op' e2' ty' h₁' =>
          simp only [Expr.Ebinop.injEq] at he
          exact (headRedex_hole_absurd h₁' ha' (he.2.1 ▸ hs)).elim
      | _ => simp at he
    | lctx_assign_left C₁ e2 ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_assign_left C₁' e2' ty' h₁' =>
          simp only [Expr.Eassign.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_assign_right C₁' e1' ty' hs' h₁' =>
          simp only [Expr.Eassign.injEq] at he
          exact (headRedex_hole_absurd h₁ ha (he.1 ▸ hs')).elim
      | _ => simp at he
    | lctx_assign_right C₁ e1 ty hs h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_assign_right C₁' e1' ty' hs' h₁' =>
          simp only [Expr.Eassign.injEq] at he
          obtain ⟨rfl, he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_assign_left C₁' e2' ty' h₁' =>
          simp only [Expr.Eassign.injEq] at he
          exact (headRedex_hole_absurd h₁' ha' (he.1 ▸ hs)).elim
      | _ => simp at he
    | lctx_assignop_left C₁ op e2 tyres ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_assignop_left C₁' op' e2' tyres' ty' h₁' =>
          simp only [Expr.Eassignop.injEq] at he
          obtain ⟨rfl, he₁, rfl, rfl, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_assignop_right C₁' op' e1' tyres' ty' hs' h₁' =>
          simp only [Expr.Eassignop.injEq] at he
          exact (headRedex_hole_absurd h₁ ha (he.2.1 ▸ hs')).elim
      | _ => simp at he
    | lctx_assignop_right C₁ op e1 tyres ty hs h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_assignop_right C₁' op' e1' tyres' ty' hs' h₁' =>
          simp only [Expr.Eassignop.injEq] at he
          obtain ⟨rfl, rfl, he₁, rfl, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_assignop_left C₁' op' e2' tyres' ty' h₁' =>
          simp only [Expr.Eassignop.injEq] at he
          exact (headRedex_hole_absurd h₁' ha' (he.2.1 ▸ hs)).elim
      | _ => simp at he
    | lctx_call_left C₁ el ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_call_left C₁' el' ty' h₁' =>
          simp only [Expr.Ecall.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_call_right C₁' e1' ty' hs' h₁' =>
          simp only [Expr.Ecall.injEq] at he
          exact (headRedex_hole_absurd h₁ ha (he.1 ▸ hs')).elim
      | _ => simp at he
    | lctx_call_right C₁ e1 ty hs h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_call_right C₁' e1' ty' hs' h₁' =>
          simp only [Expr.Ecall.injEq] at he
          obtain ⟨rfl, he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_call_left C₁' el' ty' h₁' =>
          simp only [Expr.Ecall.injEq] at he
          exact (headRedex_hole_absurd h₁' ha' (he.1 ▸ hs)).elim
      | _ => simp at he
    | lctx_builtin C₁ ef tyargs ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_builtin C₁' ef' tyargs' ty' h₁' =>
          simp only [Expr.Ebuiltin.injEq] at he
          obtain ⟨rfl, rfl, he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_list_head C₁ el h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_list_head C₁' el' h₁' =>
          simp only [Exprlist.Econs.injEq] at he
          obtain ⟨he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_list_tail C₁' e1' hs' h₁' =>
          simp only [Exprlist.Econs.injEq] at he
          exact (headRedex_hole_absurd h₁ ha (he.1 ▸ hs')).elim
    | lctx_list_tail C₁ e1 hs h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_list_tail C₁' e1' hs' h₁' =>
          simp only [Exprlist.Econs.injEq] at he
          obtain ⟨rfl, he₁⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_list_head C₁' el' h₁' =>
          simp only [Exprlist.Econs.injEq] at he
          exact (headRedex_hole_absurd h₁' ha' (he.1 ▸ hs)).elim
  · induction h using Leftcontextlist.rec (motive_1 := fun K C _ => UniqMotive k K C) with
    | lctx_top => intro _ C' a a' hC' ha ha' he; exact headRedex_top hC' ha ha' he
    | lctx_deref C₁ ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_deref C₁' ty' h₁' =>
          simp only [Expr.Ederef.injEq] at he
          obtain ⟨he₁, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_field C₁ fl ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_field C₁' fl' ty' h₁' =>
          simp only [Expr.Efield.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_rvalof C₁ ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_rvalof C₁' ty' h₁' =>
          simp only [Expr.Evalof.injEq] at he
          obtain ⟨he₁, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_addrof C₁ ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_addrof C₁' ty' h₁' =>
          simp only [Expr.Eaddrof.injEq] at he
          obtain ⟨he₁, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_cast C₁ ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_cast C₁' ty' h₁' =>
          simp only [Expr.Ecast.injEq] at he
          obtain ⟨he₁, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_seqand C₁ r2 ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_seqand C₁' r2' ty' h₁' =>
          simp only [Expr.Eseqand.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_seqor C₁ r2 ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_seqor C₁' r2' ty' h₁' =>
          simp only [Expr.Eseqor.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_condition C₁ r2 r3 ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_condition C₁' r2' r3' ty' h₁' =>
          simp only [Expr.Econdition.injEq] at he
          obtain ⟨he₁, rfl, rfl, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_comma C₁ r2 ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_comma C₁' r2' ty' h₁' =>
          simp only [Expr.Ecomma.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_paren C₁ tc ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_paren C₁' tc' ty' h₁' =>
          simp only [Expr.Eparen.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          subst_vars
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_unop C₁ op ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_unop C₁' op' ty' h₁' =>
          simp only [Expr.Eunop.injEq] at he
          obtain ⟨rfl, he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_postincr C₁ id ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_postincr C₁' id' ty' h₁' =>
          simp only [Expr.Epostincr.injEq] at he
          obtain ⟨rfl, he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_binop_left C₁ op e2 ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_binop_left C₁' op' e2' ty' h₁' =>
          simp only [Expr.Ebinop.injEq] at he
          obtain ⟨rfl, he₁, rfl, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_binop_right C₁' op' e1' ty' hs' h₁' =>
          simp only [Expr.Ebinop.injEq] at he
          exact (headRedex_hole_absurd h₁ ha (he.2.1 ▸ hs')).elim
      | _ => simp at he
    | lctx_binop_right C₁ op e1 ty hs h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_binop_right C₁' op' e1' ty' hs' h₁' =>
          simp only [Expr.Ebinop.injEq] at he
          obtain ⟨rfl, rfl, he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_binop_left C₁' op' e2' ty' h₁' =>
          simp only [Expr.Ebinop.injEq] at he
          exact (headRedex_hole_absurd h₁' ha' (he.2.1 ▸ hs)).elim
      | _ => simp at he
    | lctx_assign_left C₁ e2 ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_assign_left C₁' e2' ty' h₁' =>
          simp only [Expr.Eassign.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_assign_right C₁' e1' ty' hs' h₁' =>
          simp only [Expr.Eassign.injEq] at he
          exact (headRedex_hole_absurd h₁ ha (he.1 ▸ hs')).elim
      | _ => simp at he
    | lctx_assign_right C₁ e1 ty hs h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_assign_right C₁' e1' ty' hs' h₁' =>
          simp only [Expr.Eassign.injEq] at he
          obtain ⟨rfl, he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_assign_left C₁' e2' ty' h₁' =>
          simp only [Expr.Eassign.injEq] at he
          exact (headRedex_hole_absurd h₁' ha' (he.1 ▸ hs)).elim
      | _ => simp at he
    | lctx_assignop_left C₁ op e2 tyres ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_assignop_left C₁' op' e2' tyres' ty' h₁' =>
          simp only [Expr.Eassignop.injEq] at he
          obtain ⟨rfl, he₁, rfl, rfl, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_assignop_right C₁' op' e1' tyres' ty' hs' h₁' =>
          simp only [Expr.Eassignop.injEq] at he
          exact (headRedex_hole_absurd h₁ ha (he.2.1 ▸ hs')).elim
      | _ => simp at he
    | lctx_assignop_right C₁ op e1 tyres ty hs h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_assignop_right C₁' op' e1' tyres' ty' hs' h₁' =>
          simp only [Expr.Eassignop.injEq] at he
          obtain ⟨rfl, rfl, he₁, rfl, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_assignop_left C₁' op' e2' tyres' ty' h₁' =>
          simp only [Expr.Eassignop.injEq] at he
          exact (headRedex_hole_absurd h₁' ha' (he.2.1 ▸ hs)).elim
      | _ => simp at he
    | lctx_call_left C₁ el ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_call_left C₁' el' ty' h₁' =>
          simp only [Expr.Ecall.injEq] at he
          obtain ⟨he₁, rfl, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_call_right C₁' e1' ty' hs' h₁' =>
          simp only [Expr.Ecall.injEq] at he
          exact (headRedex_hole_absurd h₁ ha (he.1 ▸ hs')).elim
      | _ => simp at he
    | lctx_call_right C₁ e1 ty hs h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_call_right C₁' e1' ty' hs' h₁' =>
          simp only [Expr.Ecall.injEq] at he
          obtain ⟨rfl, he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_call_left C₁' el' ty' h₁' =>
          simp only [Expr.Ecall.injEq] at he
          exact (headRedex_hole_absurd h₁' ha' (he.1 ▸ hs)).elim
      | _ => simp at he
    | lctx_builtin C₁ ef tyargs ty h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_top => exact headRedex_top' hC ha ha' he
      | lctx_builtin C₁' ef' tyargs' ty' h₁' =>
          simp only [Expr.Ebuiltin.injEq] at he
          obtain ⟨rfl, rfl, he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | _ => simp at he
    | lctx_list_head C₁ el h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_list_head C₁' el' h₁' =>
          simp only [Exprlist.Econs.injEq] at he
          obtain ⟨he₁, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_list_tail C₁' e1' hs' h₁' =>
          simp only [Exprlist.Econs.injEq] at he
          exact (headRedex_hole_absurd h₁ ha (he.1 ▸ hs')).elim
    | lctx_list_tail C₁ e1 hs h₁ ih =>
      intro hC C' a a' hC' ha ha' he
      cases hC' with
      | lctx_list_tail C₁' e1' hs' h₁' =>
          simp only [Exprlist.Econs.injEq] at he
          obtain ⟨rfl, he₁⟩ := he
          obtain ⟨rfl, rfl⟩ := ih h₁ C₁' a a' h₁' ha ha' he₁; exact ⟨rfl, rfl⟩
      | lctx_list_head C₁' el' h₁' =>
          simp only [Exprlist.Econs.injEq] at he
          exact (headRedex_hole_absurd h₁' ha' (he.1 ▸ hs)).elim

/-- **Unique decomposition**: two decompositions of an expression into a left context and a
head redex are the same. -/
theorem lctx_unique {k K : Kind} {C C' : Expr → Expr} (hC : Leftcontext k K C)
    (hC' : Leftcontext k K C') {a a' : Expr} (ha : HeadRedex a) (ha' : HeadRedex a')
    (he : C a = C' a') : a = a' ∧ C = C' :=
  lctx_unique_aux.1 hC hC C' a a' hC' ha ha' he

/-! ## Inversion of expression steps -/

/-- The head step of the redex `a` in the context `C`: the context rules of
`Cstrategy.Estep`, with the context and the frame fixed. -/
inductive HStep (S : ExtSpec) (ge : CGenv) (f : Function) (C : Expr → Expr) (k : Cont)
    (e : CEnv) (m : Mem) : Expr → Trace → CState → Prop where
  | rvalof_volatile (l : Expr) (ty : CType) (b : Block) (ofs : Ptrofs) (bf : Bitfield)
      (t : Trace) (v : Val) :
      EvalSimpleLvalue ge e m l b ofs bf → DerefLoc ge ty m b ofs bf t v → ty = l.typeof →
      typeIsVolatile ty = true →
      HStep S ge f C k e m (.Evalof l ty) t (.ExprState f (C (.Eval v ty)) k e m)
  | seqand_true (r1 r2 : Expr) (ty : CType) (v : Val) :
      EvalSimpleRvalue ge e m r1 v → boolVal v r1.typeof m = some true →
      HStep S ge f C k e m (.Eseqand r1 r2 ty) E0 (.ExprState f (C (.Eparen r2 typeBool ty)) k e m)
  | seqand_false (r1 r2 : Expr) (ty : CType) (v : Val) :
      EvalSimpleRvalue ge e m r1 v → boolVal v r1.typeof m = some false →
      HStep S ge f C k e m (.Eseqand r1 r2 ty) E0 (.ExprState f (C (.Eval (.Vint 0) ty)) k e m)
  | seqor_true (r1 r2 : Expr) (ty : CType) (v : Val) :
      EvalSimpleRvalue ge e m r1 v → boolVal v r1.typeof m = some true →
      HStep S ge f C k e m (.Eseqor r1 r2 ty) E0 (.ExprState f (C (.Eval (.Vint 1) ty)) k e m)
  | seqor_false (r1 r2 : Expr) (ty : CType) (v : Val) :
      EvalSimpleRvalue ge e m r1 v → boolVal v r1.typeof m = some false →
      HStep S ge f C k e m (.Eseqor r1 r2 ty) E0 (.ExprState f (C (.Eparen r2 typeBool ty)) k e m)
  | condition (r1 r2 r3 : Expr) (ty : CType) (v : Val) (b : Bool) :
      EvalSimpleRvalue ge e m r1 v → boolVal v r1.typeof m = some b →
      HStep S ge f C k e m (.Econdition r1 r2 r3 ty) E0
        (.ExprState f (C (.Eparen (if b then r2 else r3) ty ty)) k e m)
  | assign (l r : Expr) (ty : CType) (b : Block) (ofs : Ptrofs) (bf : Bitfield) (v v1 : Val)
      (t : Trace) (m' : Mem) (v' : Val) :
      EvalSimpleLvalue ge e m l b ofs bf → EvalSimpleRvalue ge e m r v →
      semCast v r.typeof l.typeof m = some v1 → AssignLoc ge l.typeof m b ofs bf v1 t m' v' →
      ty = l.typeof →
      HStep S ge f C k e m (.Eassign l r ty) t (.ExprState f (C (.Eval v' ty)) k e m')
  | assignop (op : BinaryOperation) (l r : Expr) (tyres ty : CType) (b : Block) (ofs : Ptrofs)
      (bf : Bitfield) (v1 v2 v3 v4 : Val) (t1 t2 : Trace) (m' : Mem) (v' : Val) :
      EvalSimpleLvalue ge e m l b ofs bf → DerefLoc ge l.typeof m b ofs bf t1 v1 →
      EvalSimpleRvalue ge e m r v2 →
      semBinaryOperation ge.genvCenv op v1 l.typeof v2 r.typeof m = some v3 →
      semCast v3 tyres l.typeof m = some v4 → AssignLoc ge l.typeof m b ofs bf v4 t2 m' v' →
      ty = l.typeof →
      HStep S ge f C k e m (.Eassignop op l r tyres ty) (t1 ++ t2) (.ExprState f (C (.Eval v' ty)) k e m')
  | assignop_stuck (op : BinaryOperation) (l r : Expr) (tyres ty : CType) (b : Block)
      (ofs : Ptrofs) (bf : Bitfield) (v1 v2 : Val) (t : Trace) :
      EvalSimpleLvalue ge e m l b ofs bf → DerefLoc ge l.typeof m b ofs bf t v1 →
      EvalSimpleRvalue ge e m r v2 →
      (match semBinaryOperation ge.genvCenv op v1 l.typeof v2 r.typeof m with
       | none => True
       | some v3 => match semCast v3 tyres l.typeof m with
         | none => True
         | some v4 => ∀ t2 m' v', ¬ AssignLoc ge l.typeof m b ofs bf v4 t2 m' v') →
      ty = l.typeof →
      HStep S ge f C k e m (.Eassignop op l r tyres ty) t .Stuckstate
  | postincr (id : IncrOrDecr) (l : Expr) (ty : CType) (b : Block) (ofs : Ptrofs) (bf : Bitfield)
      (v1 v2 v3 : Val) (t1 t2 : Trace) (m' : Mem) (v' : Val) :
      EvalSimpleLvalue ge e m l b ofs bf → DerefLoc ge ty m b ofs bf t1 v1 →
      semIncrdecr ge.genvCenv id v1 ty m = some v2 → semCast v2 (incrdecrType ty) ty m = some v3 →
      AssignLoc ge ty m b ofs bf v3 t2 m' v' → ty = l.typeof →
      HStep S ge f C k e m (.Epostincr id l ty) (t1 ++ t2) (.ExprState f (C (.Eval v1 ty)) k e m')
  | postincr_stuck (id : IncrOrDecr) (l : Expr) (ty : CType) (b : Block) (ofs : Ptrofs)
      (bf : Bitfield) (v1 : Val) (t : Trace) :
      EvalSimpleLvalue ge e m l b ofs bf → DerefLoc ge ty m b ofs bf t v1 →
      (match semIncrdecr ge.genvCenv id v1 ty m with
       | none => True
       | some v2 => match semCast v2 (incrdecrType ty) ty m with
         | none => True
         | some v3 => ∀ t2 m' v', ¬ AssignLoc ge l.typeof m b ofs bf v3 t2 m' v') →
      ty = l.typeof →
      HStep S ge f C k e m (.Epostincr id l ty) t .Stuckstate
  | comma (r1 r2 : Expr) (ty : CType) (v : Val) :
      EvalSimpleRvalue ge e m r1 v → ty = r2.typeof →
      HStep S ge f C k e m (.Ecomma r1 r2 ty) E0 (.ExprState f (C r2) k e m)
  | paren (r : Expr) (tycast ty : CType) (v1 v : Val) :
      EvalSimpleRvalue ge e m r v1 → semCast v1 r.typeof tycast m = some v →
      HStep S ge f C k e m (.Eparen r tycast ty) E0 (.ExprState f (C (.Eval v ty)) k e m)
  | call (rf : Expr) (rargs : Exprlist) (ty : CType) (targs : List CType) (tres : CType)
      (cconv : CallingConvention) (vf : Val) (vargs : List Val) (fd : CFundefC) :
      classifyFun rf.typeof = .f targs tres cconv → EvalSimpleRvalue ge e m rf vf →
      EvalSimpleList ge e m rargs targs vargs → Genv.findFunct ge.genvGenv vf = some fd →
      typeOfFundef fd = .Tfunction targs tres cconv →
      HStep S ge f C k e m (.Ecall rf rargs ty) E0 (.Callstate fd vargs (.Kcall f e C ty k) m)
  | builtin (ef : ExternalFunction) (tyargs : List CType) (rargs : Exprlist) (ty : CType)
      (vargs : List Val) (t : Trace) (vres : Val) (m' : Mem) :
      EvalSimpleList ge e m rargs tyargs vargs → externalCall S ef ge vargs m t vres m' →
      HStep S ge f C k e m (.Ebuiltin ef tyargs rargs ty) t (.ExprState f (C (.Eval vres ty)) k e m')

theorem simple_eval (v : Val) (ty : CType) : Simple (.Eval v ty) = true := rfl

/-- **Inversion in a context**: every strategy step from `ExprState f (C a) k e m`, with `a`
a head redex in the left context `C`, is the head step of `a` in `C`. -/
theorem step_ctx_inv {S : ExtSpec} {ge : CGenv} {f : Function} {C : Expr → Expr} {k : Cont}
    {e : CEnv} {m : Mem} {a : Expr} {t : Trace} {s' : CState}
    (hC : Leftcontext .RV .RV C) (ha : HeadRedex a)
    (h : Cstrategy.Step S ge (.ExprState f (C a) k e m) t s') : HStep S ge f C k e m a t s' := by
  rcases h with h | h
  · generalize hs : CState.ExprState f (C a) k e m = st at h
    cases h with
    | step_expr _ r _ _ _ v ty hev _ _ =>
        injection hs with _ hr
        exact (headRedex_hole_absurd hC ha (hr ▸ hev.isSimple)).elim
    | step_rvalof_volatile _ C' l ty _ _ _ b ofs bf t v hC' hl hd hty hv =>
        injection hs with hf hca hk he hm; subst hf hk he hm
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Evalof l ty) ha ⟨hl.isSimple, hty ▸ hv⟩ hca
        exact .rvalof_volatile l ty b ofs bf t v hl hd hty hv
    | step_seqand_true _ C' r1 r2 ty _ _ _ v hC' hr hb =>
        injection hs with hf hca hk he hm; subst hf hk he hm
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Eseqand r1 r2 ty) ha hr.isSimple hca
        exact .seqand_true r1 r2 ty v hr hb
    | step_seqand_false _ C' r1 r2 ty _ _ _ v hC' hr hb =>
        injection hs with hf hca hk he hm; subst hf hk he hm
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Eseqand r1 r2 ty) ha hr.isSimple hca
        exact .seqand_false r1 r2 ty v hr hb
    | step_seqor_true _ C' r1 r2 ty _ _ _ v hC' hr hb =>
        injection hs with hf hca hk he hm; subst hf hk he hm
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Eseqor r1 r2 ty) ha hr.isSimple hca
        exact .seqor_true r1 r2 ty v hr hb
    | step_seqor_false _ C' r1 r2 ty _ _ _ v hC' hr hb =>
        injection hs with hf hca hk he hm; subst hf hk he hm
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Eseqor r1 r2 ty) ha hr.isSimple hca
        exact .seqor_false r1 r2 ty v hr hb
    | step_condition _ C' r1 r2 r3 ty _ _ _ v b hC' hr hb =>
        injection hs with hf hca hk he hm; subst hf hk he hm
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Econdition r1 r2 r3 ty) ha hr.isSimple hca
        exact .condition r1 r2 r3 ty v b hr hb
    | step_assign _ C' l r ty _ _ _ b ofs bf v v1 t m' v' hC' hl hr hc has hty =>
        injection hs with hf hca hk he hm; subst hf hk he hm
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Eassign l r ty) ha ⟨hl.isSimple, hr.isSimple⟩ hca
        exact .assign l r ty b ofs bf v v1 t m' v' hl hr hc has hty
    | step_assignop _ C' op l r tyres ty _ _ _ b ofs bf v1 v2 v3 v4 t1 t2 m' v' t hC' hl hd hr
        hop hc has hty ht =>
        injection hs with hf hca hk he hm; subst hf hk he hm ht
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Eassignop op l r tyres ty) ha ⟨hl.isSimple, hr.isSimple⟩ hca
        exact .assignop op l r tyres ty b ofs bf v1 v2 v3 v4 t1 t2 m' v' hl hd hr hop hc has hty
    | step_assignop_stuck _ C' op l r tyres ty _ _ _ b ofs bf v1 v2 t hC' hl hd hr hst hty =>
        injection hs with hf hca hk he hm; subst hf hk he hm
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Eassignop op l r tyres ty) ha ⟨hl.isSimple, hr.isSimple⟩ hca
        exact .assignop_stuck op l r tyres ty b ofs bf v1 v2 t hl hd hr hst hty
    | step_postincr _ C' id l ty _ _ _ b ofs bf v1 v2 v3 t1 t2 m' v' t hC' hl hd hi hc has hty ht =>
        injection hs with hf hca hk he hm; subst hf hk he hm ht
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Epostincr id l ty) ha hl.isSimple hca
        exact .postincr id l ty b ofs bf v1 v2 v3 t1 t2 m' v' hl hd hi hc has hty
    | step_postincr_stuck _ C' id l ty _ _ _ b ofs bf v1 t hC' hl hd hst hty =>
        injection hs with hf hca hk he hm; subst hf hk he hm
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Epostincr id l ty) ha hl.isSimple hca
        exact .postincr_stuck id l ty b ofs bf v1 t hl hd hst hty
    | step_comma _ C' r1 r2 ty _ _ _ v hC' hr hty =>
        injection hs with hf hca hk he hm; subst hf hk he hm
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Ecomma r1 r2 ty) ha hr.isSimple hca
        exact .comma r1 r2 ty v hr hty
    | step_paren _ C' r tycast ty _ _ _ v1 v hC' hr hc =>
        injection hs with hf hca hk he hm; subst hf hk he hm
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Eparen r tycast ty) ha hr.isSimple hca
        exact .paren r tycast ty v1 v hr hc
    | step_call _ C' rf rargs ty _ _ _ targs tres cconv vf vargs fd hC' hcl hrf hargs hfd hty =>
        injection hs with hf hca hk he hm; subst hf hk he hm
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Ecall rf rargs ty) ha ⟨hrf.isSimple, hargs.isSimpleList⟩ hca
        exact .call rf rargs ty targs tres cconv vf vargs fd hcl hrf hargs hfd hty
    | step_builtin _ C' ef tyargs rargs ty _ _ _ vargs t vres m' hC' hargs hcall =>
        injection hs with hf hca hk he hm; subst hf hk he hm
        obtain ⟨rfl, rfl⟩ := lctx_unique hC hC' (a' := .Ebuiltin ef tyargs rargs ty) ha hargs.isSimpleList hca
        exact .builtin ef tyargs rargs ty vargs t vres m' hargs hcall
  · generalize hs : CState.ExprState f (C a) k e m = st at h
    cases h <;> first
      | (cases hs; done)
      | (injection hs with _ hca
         exact (headRedex_hole_absurd hC ha (by rw [hca]; rfl)).elim)

/-- From a simple expression that is not a value, the only step is `step_expr`. -/
theorem step_simple_inv {S : ExtSpec} {ge : CGenv} {f : Function} {r : Expr} {k : Cont}
    {e : CEnv} {m : Mem} {t : Trace} {s' : CState} (hr : Simple r = true)
    (hnv : ∀ v ty, r ≠ .Eval v ty)
    (h : Cstrategy.Step S ge (.ExprState f r k e m) t s') :
    ∃ v, EvalSimpleRvalue ge e m r v ∧ t = E0 ∧ s' = .ExprState f (.Eval v r.typeof) k e m := by
  rcases h with h | h
  · generalize hs : CState.ExprState f r k e m = st at h
    cases h with
    | step_expr _ r' _ _ _ v ty hev _ hty =>
        injection hs with hf hr' hk he hm; subst hf hr' hk he hm hty
        exact ⟨v, hev, rfl, rfl⟩
    | step_rvalof_volatile _ C' l ty _ _ _ b ofs bf t v hC' hl _ hty hv =>
        injection hs with _ hca
        exact (headRedex_hole_absurd hC' (a := .Evalof l ty) ⟨hl.isSimple, hty ▸ hv⟩
          (hca ▸ hr)).elim
    | step_seqand_true _ C' r1 _ _ _ _ _ _ hC' hr1 _ | step_seqand_false _ C' r1 _ _ _ _ _ _ hC' hr1 _
    | step_seqor_true _ C' r1 _ _ _ _ _ _ hC' hr1 _ | step_seqor_false _ C' r1 _ _ _ _ _ _ hC' hr1 _ =>
        injection hs with _ hca
        exact (headRedex_hole_absurd hC' (by exact hr1.isSimple) (hca ▸ hr)).elim
    | step_condition _ C' r1 _ _ _ _ _ _ _ _ hC' hr1 _ | step_comma _ C' r1 _ _ _ _ _ _ hC' hr1 _ =>
        injection hs with _ hca
        exact (headRedex_hole_absurd hC' (by exact hr1.isSimple) (hca ▸ hr)).elim
    | step_paren _ C' r1 _ _ _ _ _ _ _ hC' hr1 _ =>
        injection hs with _ hca
        exact (headRedex_hole_absurd hC' (by exact hr1.isSimple) (hca ▸ hr)).elim
    | step_assign _ C' l r1 _ _ _ _ _ _ _ _ _ _ _ _ hC' hl hr1 _ _ _ =>
        injection hs with _ hca
        exact (headRedex_hole_absurd hC' (a := .Eassign l r1 _) ⟨hl.isSimple, hr1.isSimple⟩
          (hca ▸ hr)).elim
    | step_assignop _ C' _ l r1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC' hl _ hr1 _ _ _ _ _ =>
        injection hs with _ hca
        exact (headRedex_hole_absurd hC' (a := .Eassignop _ l r1 _ _) ⟨hl.isSimple, hr1.isSimple⟩
          (hca ▸ hr)).elim
    | step_assignop_stuck _ C' _ l r1 _ _ _ _ _ _ _ _ _ _ _ hC' hl _ hr1 _ _ =>
        injection hs with _ hca
        exact (headRedex_hole_absurd hC' (a := .Eassignop _ l r1 _ _) ⟨hl.isSimple, hr1.isSimple⟩
          (hca ▸ hr)).elim
    | step_postincr _ C' _ l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC' hl _ _ _ _ _ _ =>
        injection hs with _ hca
        exact (headRedex_hole_absurd hC' (a := .Epostincr _ l _) hl.isSimple (hca ▸ hr)).elim
    | step_postincr_stuck _ C' _ l _ _ _ _ _ _ _ _ _ hC' hl _ _ _ =>
        injection hs with _ hca
        exact (headRedex_hole_absurd hC' (a := .Epostincr _ l _) hl.isSimple (hca ▸ hr)).elim
    | step_call _ C' rf rargs _ _ _ _ _ _ _ _ _ _ hC' _ hrf hargs _ _ =>
        injection hs with _ hca
        exact (headRedex_hole_absurd hC' (a := .Ecall rf rargs _) ⟨hrf.isSimple, hargs.isSimpleList⟩
          (hca ▸ hr)).elim
    | step_builtin _ C' _ _ rargs _ _ _ _ _ _ _ _ hC' hargs _ =>
        injection hs with _ hca
        exact (headRedex_hole_absurd hC' (a := .Ebuiltin _ _ rargs _) hargs.isSimpleList
          (hca ▸ hr)).elim
  · generalize hs : CState.ExprState f r k e m = st at h
    cases h <;> first
      | (cases hs; done)
      | (injection hs with _ hr'; exact absurd hr' (hnv _ _))

/-- A left context whose result is a value is the trivial one. -/
theorem ctx_eq_eval {k K : Kind} {C : Expr → Expr} (hC : Leftcontext k K C) {a : Expr} {v : Val}
    {ty : CType} (h : C a = .Eval v ty) : a = .Eval v ty := by
  cases hC <;> simp_all

/-- From a value, the strategy takes only statement steps. -/
theorem step_val_inv {S : ExtSpec} {ge : CGenv} {f : Function} {v : Val} {ty : CType}
    {k : Cont} {e : CEnv} {m : Mem} {t : Trace} {s' : CState}
    (h : Cstrategy.Step S ge (.ExprState f (.Eval v ty) k e m) t s') :
    Sstep S ge (.ExprState f (.Eval v ty) k e m) t s' := by
  rcases h with h | h
  · exfalso
    generalize hs : CState.ExprState f (.Eval v ty) k e m = st at h
    cases h with
    | step_expr _ r _ _ _ _ _ _ hne _ =>
        injection hs with _ hr; subst hr; exact hne
    | _ =>
        injection hs with _ hca
        have := ctx_eq_eval ‹Leftcontext .RV .RV _› hca.symm
        simp at this
  · exact h

end WP
end CsemDirect
end SafeCompCert
