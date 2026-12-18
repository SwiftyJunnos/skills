/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.UnorderedR2
import SafeCompCert.InertDebtExpr

/-!
# Semantics of inert operands (R2, U3)

R2 (`UnorderedR2`) lets an unordered node contain *inert* siblings next to
its one effectful operand.  This file establishes the semantic facts the
rest of the R2 chain relies on:

* **positions** (`inertK_context_closed`, `inertK_subst`): a Csem `Context`
  position of an inert expression carries an inert subterm, and plugging an
  inert term of the same type back yields an inert expression;
* **redexes** (`inertK_lred`, `inertK_rred`, `inertK_not_callred`,
  `inertK_hasRed`): every Csem head reduction at a position of an inert
  expression is an `InertDebt.InertRed` (silent, memory preserving; never a
  call or a builtin) — this needs no binding hypothesis;
* **memory independence** (`inertRed_lred`, `inertRed_rred`,
  `inertRed_any_mem`): an `InertRed` fires in every memory with trace `E0`
  and leaves the memory unchanged;
* **progress** (`inertK_immSafe`, `inertK_sub_immSafe`): under
  `BoundE ge e` an inert expression, and each of its subpositions, is
  immediately safe in every memory;
* **preservation** (`inert_preserved`, `istep_inert`, `istepN_inert`):
  reducing an inert expression anywhere yields an inert expression (values
  and `Eloc .Full` are inert);
* **simple evaluation** (`inert_evalSimple`, `inertL_evalSimple`): under
  `BoundE ge e` an inert expression has a Cstrategy simple value that does
  not depend on the memory, is unique (`inert_evalSimple_unique`), and is
  exactly the value at the end of its Csem inert reduction sequence
  (`inert_istepN_val`, `inert_istepN_eval_eq`);
* **discipline** (`inertK_noUnseqR2`): inert expressions satisfy the R2
  discipline for any binding predicate.
-/

namespace SafeCompCert
namespace InertSem

open CompCert
open CsemPositions
open UnorderedR2
open InertDebt

variable {S : ExtSpec} {ge : CGenv} {e : CEnv}

/-! ## Context inversion -/

/-- Expressions without context positions. -/
def Atom : Expr → Prop
  | .Eval _ _ | .Evar _ _ | .Eloc _ _ _ _ | .Esizeof _ _ | .Ealignof _ _ => True
  | _ => False

/-- The only context of an atom is the identity. -/
theorem ctx_atom {K K₀ : Kind} {C : Expr → Expr} {r a : Expr}
    (hC : Context K K₀ C) (heq : C r = a) (ha : Atom a) :
    K = K₀ ∧ r = a ∧ ∀ x, C x = x := by
  subst heq
  cases hC <;> simp_all [Atom]

theorem ctx_addrof_inv {K K₀ : Kind} {C : Expr → Expr} {r l : Expr} {ty : CType}
    (hC : Context K K₀ C) (heq : C r = .Eaddrof l ty) :
    (K = K₀ ∧ r = .Eaddrof l ty ∧ ∀ x, C x = x) ∨
      (K₀ = .RV ∧ ∃ C', Context K .LV C' ∧ C' r = l ∧ ∀ x, C x = .Eaddrof (C' x) ty) := by
  cases hC with
  | ctx_top => exact Or.inl ⟨rfl, heq, fun _ => rfl⟩
  | ctx_addrof C' _ hC' =>
      simp only [Expr.Eaddrof.injEq] at heq
      obtain ⟨hl, rfl⟩ := heq
      exact Or.inr ⟨rfl, C', hC', hl, fun _ => rfl⟩
  | _ => simp at heq

theorem ctx_valof_inv {K K₀ : Kind} {C : Expr → Expr} {r l : Expr} {ty : CType}
    (hC : Context K K₀ C) (heq : C r = .Evalof l ty) :
    (K = K₀ ∧ r = .Evalof l ty ∧ ∀ x, C x = x) ∨
      (K₀ = .RV ∧ ∃ C', Context K .LV C' ∧ C' r = l ∧ ∀ x, C x = .Evalof (C' x) ty) := by
  cases hC with
  | ctx_top => exact Or.inl ⟨rfl, heq, fun _ => rfl⟩
  | ctx_rvalof C' _ hC' =>
      simp only [Expr.Evalof.injEq] at heq
      obtain ⟨hl, rfl⟩ := heq
      exact Or.inr ⟨rfl, C', hC', hl, fun _ => rfl⟩
  | _ => simp at heq

/-! ## Shape of inert expressions -/

theorem inertL_atom {B : BoundPred} {a : Expr} (h : InertL B a) : Atom a := by
  cases h <;> trivial

/-- The context positions of an inert l-value: the top only. -/
theorem inertL_ctx {B : BoundPred} {K : Kind} {C : Expr → Expr} {r a : Expr}
    (ha : InertL B a) (hC : Context K .LV C) (heq : C r = a) :
    K = .LV ∧ r = a ∧ ∀ x, C x = x :=
  ctx_atom hC heq (inertL_atom ha)

/-- The context positions of an inert r-value: the top, or the inert l-value
operand of `Eaddrof` / `Evalof`. -/
theorem inert_ctx {B : BoundPred} {K : Kind} {C : Expr → Expr} {r a : Expr}
    (ha : Inert B a) (hC : Context K .RV C) (heq : C r = a) :
    (K = .RV ∧ r = a ∧ ∀ x, C x = x) ∨
      (K = .LV ∧ InertL B r ∧
        ((∃ ty, a = .Eaddrof r ty ∧ ∀ x, C x = .Eaddrof x ty) ∨
         (∃ ty, a = .Evalof r ty ∧ decays ty = true ∧ r.typeof = ty ∧
            ∀ x, C x = .Evalof x ty))) := by
  cases ha with
  | val | sizeof | alignof => exact Or.inl (ctx_atom hC heq trivial)
  | @addrof l ty hl =>
      rcases ctx_addrof_inv hC heq with h | ⟨-, C', hC', hl', hc⟩
      · exact Or.inl h
      · obtain ⟨rfl, rfl, hid⟩ := inertL_ctx hl hC' hl'
        exact Or.inr ⟨rfl, hl, Or.inl ⟨ty, rfl, fun x => by rw [hc, hid]⟩⟩
  | @valof l ty hl hd hty =>
      rcases ctx_valof_inv hC heq with h | ⟨-, C', hC', hl', hc⟩
      · exact Or.inl h
      · obtain ⟨rfl, rfl, hid⟩ := inertL_ctx hl hC' hl'
        exact Or.inr ⟨rfl, hl, Or.inr ⟨ty, rfl, hd, hty, fun x => by rw [hc, hid]⟩⟩

/-- **Context closure.**  A context position of an inert expression carries
an inert subterm (of the position's kind). -/
theorem inertK_context_closed {B : BoundPred} {K K₀ : Kind} {C : Expr → Expr} {r a : Expr}
    (ha : InertK B K₀ a) (hC : Context K K₀ C) (heq : a = C r) : InertK B K r := by
  cases K₀ with
  | LV =>
      obtain ⟨rfl, rfl, -⟩ := inertL_ctx ha hC heq.symm
      exact ha
  | RV =>
      rcases inert_ctx ha hC heq.symm with ⟨rfl, rfl, -⟩ | ⟨rfl, hl, -⟩
      · exact ha
      · exact hl

/-- **Substitution.**  Replacing the subterm at a context position of an
inert expression by an inert term of the same type yields an inert
expression. -/
theorem inertK_subst {B : BoundPred} {K K₀ : Kind} {C : Expr → Expr} {r r' : Expr}
    (ha : InertK B K₀ (C r)) (hC : Context K K₀ C) (hr' : InertK B K r')
    (hty : r'.typeof = r.typeof) : InertK B K₀ (C r') := by
  cases K₀ with
  | LV =>
      obtain ⟨rfl, -, hid⟩ := inertL_ctx (B := B) ha hC rfl
      rw [hid]; exact hr'
  | RV =>
      rcases inert_ctx (B := B) ha hC rfl with ⟨rfl, -, hid⟩ |
          ⟨rfl, -, ⟨ty, -, hc⟩ | ⟨ty, -, hd, hrty, hc⟩⟩
      · rw [hid]; exact hr'
      · rw [hc]; exact .addrof hr'
      · rw [hc]; exact .valof hr' hd (hty.trans hrty)

/-! ## Inert reductions -/

theorem inertRed_typeof_eq {K : Kind} {r r' : Expr} (h : InertRed ge e K r r') :
    r'.typeof = r.typeof := by
  cases h <;> rfl

/-- The result of an inert reduction is inert (a full location or a value). -/
theorem inertRed_inertK_result {B : BoundPred} {K : Kind} {r r' : Expr}
    (h : InertRed ge e K r r') : InertK B K r' := by
  cases h
  · exact InertL.loc
  · exact InertL.loc
  all_goals exact Inert.val

/-- An inert reduction is an l-value head reduction in every memory. -/
theorem inertRed_lred {r r' : Expr} (h : InertRed ge e .LV r r') (m : Mem) :
    Lred ge e r m r' m := by
  cases h with
  | var_local hx => exact .red_var_local _ _ _ _ hx
  | var_global hx hs => exact .red_var_global _ _ _ _ hx hs

/-- An inert reduction is a silent r-value head reduction in every memory. -/
theorem inertRed_rred {r r' : Expr} (h : InertRed ge e .RV r r') (m : Mem) :
    Rred S ge r m E0 r' m := by
  cases h with
  | addrof => exact .red_addrof _ _ _ _ _
  | rvalof_decay hd => exact .red_rvalof _ _ _ _ _ _ _ (InertRed.decays_derefLoc hd)
  | sizeof => exact .red_sizeof _ _ _
  | alignof => exact .red_alignof _ _ _

/-- **Memory independence.**  An inert reduction is a pure Csem head
reduction (`Lred`, or `Rred` with `E0`, not a builtin) in every memory, and
leaves the memory unchanged (re-export of `InertDebt.InertRed.red`). -/
theorem inertRed_any_mem {K : Kind} {r r' : Expr} (h : InertRed ge e K r r') (m : Mem) :
    CsemPureStep.Red S ge e m K r r' m :=
  h.red m

/-- An inert reduction is never a builtin. -/
theorem inertRed_not_builtin {K : Kind} {r r' : Expr} (h : InertRed ge e K r r') :
    ¬ CsemPureStep.IsBuiltin r := by
  cases h <;> simp [CsemPureStep.IsBuiltin]

/-! ## Csem redexes inside inert expressions -/

section Redexes

variable {B : BoundPred} {K₀ : Kind} {C : Expr → Expr} {r a : Expr}

/-- An l-value head reduction at a position of an inert expression is an
inert reduction (and preserves the memory). -/
theorem inertK_lred {r' : Expr} {m m' : Mem}
    (ha : InertK B K₀ a) (hC : Context .LV K₀ C) (heq : a = C r)
    (hl : Lred ge e r m r' m') : InertRed ge e .LV r r' ∧ m' = m := by
  have hr : InertL B r := inertK_context_closed ha hC heq
  cases hr with
  | var => cases hl with
    | red_var_local _ _ _ _ hx => exact ⟨.var_local hx, rfl⟩
    | red_var_global _ _ _ _ hx hs => exact ⟨.var_global hx hs, rfl⟩
  | loc => cases hl

/-- An r-value head reduction at a position of an inert expression is an
inert reduction: silent, memory preserving (in particular never a
builtin). -/
theorem inertK_rred {r' : Expr} {m m' : Mem} {t : Trace}
    (ha : InertK B K₀ a) (hC : Context .RV K₀ C) (heq : a = C r)
    (hr : Rred S ge r m t r' m') : InertRed ge e .RV r r' ∧ t = E0 ∧ m' = m := by
  have hi : Inert B r := inertK_context_closed ha hC heq
  cases hi with
  | val => cases hr
  | sizeof => cases hr; exact ⟨.sizeof, rfl, rfl⟩
  | alignof => cases hr; exact ⟨.alignof, rfl, rfl⟩
  | addrof hl =>
      cases hl with
      | var => cases hr
      | loc => cases hr; exact ⟨.addrof, rfl, rfl⟩
  | valof hl hd hty =>
      cases hl with
      | var => cases hr
      | @loc b o ty' =>
          cases hty
          have hi := InertRed.rvalof_decay (ge := ge) (e := e) (b := b) (o := o) (ty := ty') hd
          obtain ⟨rfl, rfl, rfl⟩ := hi.rred_eq hr
          exact ⟨hi, rfl, rfl⟩

/-- No call is enabled at a position of an inert expression. -/
theorem inertK_not_callred {m : Mem} {fd : CFundefC} {vs : List Val} {ty : CType}
    (ha : InertK B K₀ a) (hC : Context .RV K₀ C) (heq : a = C r) :
    ¬ Callred ge r m fd vs ty := by
  intro hc
  have hi : Inert B r := inertK_context_closed ha hC heq
  cases hc; cases hi

/-- No builtin sits at a position of an inert expression. -/
theorem inertK_not_builtin {K : Kind}
    (ha : InertK B K₀ a) (hC : Context K K₀ C) (heq : a = C r) :
    ¬ CsemPureStep.IsBuiltin r := by
  have hi : InertK B K r := inertK_context_closed ha hC heq
  cases K <;> cases hi <;> simp [CsemPureStep.IsBuiltin]

/-- **Every redex at a position of an inert expression is inert.**  Any
Csem head reduction (`Lred`, `Rred`, `Callred`) enabled at a context
position of an inert expression is an `InertRed` redex. -/
theorem inertK_hasRed {K : Kind} {m : Mem}
    (ha : InertK B K₀ a) (hC : Context K K₀ C) (heq : a = C r)
    (hred : HasRed S ge e m K r) : ∃ r', InertRed ge e K r r' := by
  cases K with
  | LV =>
      obtain ⟨r', m', hl⟩ := hred
      exact ⟨r', (inertK_lred ha hC heq hl).1⟩
  | RV =>
      rcases hred with ⟨t, r', m', hr⟩ | ⟨fd, vs, ty, hc⟩
      · exact ⟨r', (inertK_rred ha hC heq hr).1⟩
      · exact absurd hc (inertK_not_callred ha hC heq)

/-- Packaged form: a pure head reduction at a position of an inert
expression is an inert reduction with unchanged memory. -/
theorem inertK_red {K : Kind} {r' : Expr} {m m' : Mem}
    (ha : InertK B K₀ a) (hC : Context K K₀ C) (heq : a = C r)
    (hred : CsemPureStep.Red S ge e m K r r' m') : InertRed ge e K r r' ∧ m' = m := by
  cases hred with
  | lred hl => exact inertK_lred ha hC heq hl
  | rred hr _ =>
      obtain ⟨hi, -, hm⟩ := inertK_rred ha hC heq hr
      exact ⟨hi, hm⟩

/-- **An inert operand against any Csem redex** of the enclosing
expression.  If an inert subterm `a` sits at position `C₀` and a head redex
`r` at position `C` of the same expression, then either `r` lies inside `a`
(and is an `InertRed` redex), or `a` is already in normal form (a value or
location child of the redex `r`), or the two positions are disjoint. -/
theorem inertK_vs_redex {K : Kind} {C₀ : Expr → Expr} {m : Mem}
    (hC₀ : Context K₀ .RV C₀) (ha : InertK B K₀ a) (hC : Context K .RV C)
    (heq : C₀ a = C r) (hred : HasRed S ge e m K r) :
    (∃ r' inner, InertRed ge e K r r' ∧ Context K K₀ inner ∧ a = inner r ∧
        ∀ x, C x = C₀ (inner x)) ∨
      Ready K₀ a ∨ Disjoint0 .RV K₀ K C₀ a C r := by
  rcases classify0 hC₀ hC heq with ⟨i, hi, hr, hc⟩ | ⟨i, hi, ha', hc⟩ | hd
  · subst hr
    rcases inside_ready hi (hasRed_childrenReady hred) with ⟨rfl, hid⟩ | hready
    · obtain ⟨r', hr'⟩ := inertK_hasRed ha (.ctx_top _) rfl (by rw [hid] at hred; exact hred)
      refine Or.inl ⟨r', fun x => x, by rw [hid]; exact hr', .ctx_top _, (hid a).symm, ?_⟩
      intro x; rw [hc, hid]
    · exact Or.inr (Or.inl hready)
  · obtain ⟨r', hr'⟩ := inertK_hasRed ha hi ha' hred
    exact Or.inl ⟨r', i, hr', hi, ha', hc⟩
  · exact Or.inr (Or.inr hd)

end Redexes

/-! ## Progress -/

/-- **Inert expressions are immediately safe** in every memory under the
runtime binding predicate. -/
theorem inertK_immSafe {K : Kind} {a : Expr} (ha : InertK (BoundE ge e) K a) (m : Mem) :
    ImmSafe S ge e K a m := by
  have hvar : ∀ {x ty}, BoundE ge e x ty →
      ∃ b, InertRed ge e .LV (.Evar x ty) (.Eloc b Ptrofs.zero .Full ty) := by
    rintro x ty (⟨b, hx⟩ | ⟨hx, b, hs⟩)
    · exact ⟨b, .var_local hx⟩
    · exact ⟨b, .var_global hx hs⟩
  cases K with
  | LV =>
      cases ha with
      | var hx => obtain ⟨_, hi⟩ := hvar hx; exact hi.immSafe m
      | loc => exact .imm_safe_loc _ _ _ _ _
  | RV =>
      cases ha with
      | val => exact .imm_safe_val _ _ _
      | sizeof => exact (InertRed.sizeof (ge := ge) (e := e)).immSafe m
      | alignof => exact (InertRed.alignof (ge := ge) (e := e)).immSafe m
      | addrof hl =>
          cases hl with
          | var hx =>
              obtain ⟨_, hi⟩ := hvar hx
              exact context_immSafe (.ctx_addrof _ _ _ (.ctx_top _)) (hi.hasRed m)
          | loc => exact (InertRed.addrof (ge := ge) (e := e)).immSafe m
      | valof hl hd hty =>
          cases hl with
          | var hx =>
              obtain ⟨_, hi⟩ := hvar hx
              exact context_immSafe (.ctx_rvalof _ _ _ (.ctx_top _)) (hi.hasRed m)
          | loc =>
              cases hty
              exact (InertRed.rvalof_decay (ge := ge) (e := e) hd).immSafe m

/-- Every context position of an inert expression is immediately safe. -/
theorem inertK_sub_immSafe {K K₀ : Kind} {C : Expr → Expr} {r a : Expr}
    (ha : InertK (BoundE ge e) K₀ a) (hC : Context K K₀ C) (heq : a = C r) (m : Mem) :
    ImmSafe S ge e K r m :=
  inertK_immSafe (inertK_context_closed ha hC heq) m

/-- An inert r-value is `NotStuck` in every memory. -/
theorem inert_notStuck {a : Expr} (ha : Inert (BoundE ge e) a) (m : Mem) :
    NotStuck S ge e a m :=
  fun _ _ _ hC heq => inertK_sub_immSafe (K₀ := .RV) ha hC heq m

/-! ## Preservation -/

/-- **Preservation.**  Reducing an inert expression at any context position
yields an inert expression (a value or a full location when the reduction is
at the top). -/
theorem inert_preserved {B : BoundPred} {K K₀ : Kind} {C : Expr → Expr} {r r' : Expr}
    (ha : InertK B K₀ (C r)) (hC : Context K K₀ C) (hi : InertRed ge e K r r') :
    InertK B K₀ (C r') :=
  inertK_subst ha hC (inertRed_inertK_result hi) (inertRed_typeof_eq hi)

/-- Preservation along a Csem head reduction at a position of an inert
expression. -/
theorem inert_preserved_red {B : BoundPred} {K K₀ : Kind} {C : Expr → Expr}
    {r r' : Expr} {m m' : Mem}
    (ha : InertK B K₀ (C r)) (hC : Context K K₀ C)
    (hred : CsemPureStep.Red S ge e m K r r' m') : InertK B K₀ (C r') :=
  inert_preserved ha hC (inertK_red ha hC rfl hred).1

theorem istep_inert {B : BoundPred} {a a' : Expr} (ha : Inert B a) (h : IStep ge e a a') :
    Inert B a' := by
  obtain ⟨C, K, r, r', hC, hi, rfl, rfl⟩ := h
  exact inert_preserved (K₀ := .RV) ha hC hi

theorem istepN_inert {B : BoundPred} {n : Nat} {a a' : Expr} (ha : Inert B a)
    (h : IStepN ge e n a a') : Inert B a' := by
  induction h with
  | zero => exact ha
  | succ h₁ _ ih => exact ih (istep_inert ha h₁)

/-! ## Simple evaluation -/

theorem boundE_evalSimpleLvalue {x : Ident} {ty : CType} (hx : BoundE ge e x ty) :
    ∃ b, ∀ m, Cstrategy.EvalSimpleLvalue ge e m (.Evar x ty) b Ptrofs.zero .Full := by
  rcases hx with ⟨b, hx⟩ | ⟨hx, b, hs⟩
  · exact ⟨b, fun _ => .esl_var_local _ _ _ hx⟩
  · exact ⟨b, fun _ => .esl_var_global _ _ _ hx hs⟩

/-- **Simple evaluation of inert l-values**, independent of the memory. -/
theorem inertL_evalSimple {a : Expr} (ha : InertL (BoundE ge e) a) :
    ∃ b o, ∀ m, Cstrategy.EvalSimpleLvalue ge e m a b o .Full := by
  cases ha with
  | var hx => obtain ⟨b, h⟩ := boundE_evalSimpleLvalue hx; exact ⟨b, _, h⟩
  | loc => exact ⟨_, _, fun _ => .esl_loc _ _ _ _⟩

/-- **Simple evaluation of inert r-values**, independent of the memory. -/
theorem inert_evalSimple {a : Expr} (ha : Inert (BoundE ge e) a) :
    ∃ v, ∀ m, Cstrategy.EvalSimpleRvalue ge e m a v := by
  cases ha with
  | val => exact ⟨_, fun _ => .esr_val _ _⟩
  | sizeof => exact ⟨_, fun _ => .esr_sizeof _ _⟩
  | alignof => exact ⟨_, fun _ => .esr_alignof _ _⟩
  | addrof hl =>
      obtain ⟨b, o, h⟩ := inertL_evalSimple hl
      exact ⟨.Vptr b o, fun m => .esr_addrof _ _ _ _ (h m)⟩
  | valof hl hd hty =>
      obtain ⟨b, o, h⟩ := inertL_evalSimple hl
      exact ⟨.Vptr b o, fun m => .esr_rvalof _ _ _ _ _ _ (h m) hty.symm
        (typeIsVolatile_of_decays hd) (InertRed.decays_derefLoc hd)⟩

/-! ### Uniqueness (memory independence of the value) -/

theorem derefLoc_decays_eq {ty : CType} (hd : decays ty = true) {m : Mem} {b : Block}
    {o : Ptrofs} {t : Trace} {v : Val} (h : DerefLoc ge ty m b o .Full t v) :
    t = E0 ∧ v = .Vptr b o := by
  unfold decays at hd
  cases h <;> simp_all

theorem inertL_evalSimple_unique {B : BoundPred} {a : Expr} (ha : InertL B a) {m m' : Mem}
    {b b' : Block} {o o' : Ptrofs} {bf bf' : Bitfield}
    (h : Cstrategy.EvalSimpleLvalue ge e m a b o bf)
    (h' : Cstrategy.EvalSimpleLvalue ge e m' a b' o' bf') :
    b = b' ∧ o = o' ∧ bf = bf' := by
  cases ha with
  | var =>
      cases h with
      | esl_var_local _ _ _ hx =>
          cases h' with
          | esl_var_local _ _ _ hx' => rw [hx] at hx'; cases hx'; exact ⟨rfl, rfl, rfl⟩
          | esl_var_global _ _ _ hx' => rw [hx] at hx'; cases hx'
      | esl_var_global _ _ _ hx hs =>
          cases h' with
          | esl_var_local _ _ _ hx' => rw [hx] at hx'; cases hx'
          | esl_var_global _ _ _ _ hs' => rw [hs] at hs'; cases hs'; exact ⟨rfl, rfl, rfl⟩
  | loc => cases h; cases h'; exact ⟨rfl, rfl, rfl⟩

/-- An inert l-value always evaluates to a full (non-bitfield) location. -/
theorem inertL_evalSimple_full {B : BoundPred} {a : Expr} (ha : InertL B a) {m : Mem}
    {b : Block} {o : Ptrofs} {bf : Bitfield} (h : Cstrategy.EvalSimpleLvalue ge e m a b o bf) :
    bf = .Full := by
  cases ha <;> cases h <;> rfl

/-- The simple value of an inert r-value is unique and does not depend on
the memory. -/
theorem inert_evalSimple_unique {B : BoundPred} {a : Expr} (ha : Inert B a) {m m' : Mem}
    {v v' : Val} (h : Cstrategy.EvalSimpleRvalue ge e m a v)
    (h' : Cstrategy.EvalSimpleRvalue ge e m' a v') : v = v' := by
  cases ha with
  | val => cases h; cases h'; rfl
  | sizeof => cases h; cases h'; rfl
  | alignof => cases h; cases h'; rfl
  | addrof hl =>
      cases h with
      | esr_addrof _ _ _ _ hl₁ =>
          cases h' with
          | esr_addrof _ _ _ _ hl₂ =>
              obtain ⟨rfl, rfl, -⟩ := inertL_evalSimple_unique hl hl₁ hl₂
              rfl
  | valof hl hd _ =>
      cases h with
      | esr_rvalof _ _ _ _ _ _ hl₁ _ _ hdl₁ =>
          cases h' with
          | esr_rvalof _ _ _ _ _ _ hl₂ _ _ hdl₂ =>
              obtain ⟨rfl, rfl, rfl⟩ := inertL_evalSimple_unique hl hl₁ hl₂
              cases inertL_evalSimple_full hl hl₁
              rw [(derefLoc_decays_eq hd hdl₁).2, (derefLoc_decays_eq hd hdl₂).2]

/-! ### Agreement with the Csem inert reduction sequence -/

/-- An inert step preserves the simple value of an inert r-value. -/
theorem istep_evalSimple {B : BoundPred} {a a' : Expr} {m : Mem} {v : Val}
    (ha : Inert B a) (hs : IStep ge e a a') (hv : Cstrategy.EvalSimpleRvalue ge e m a v) :
    Cstrategy.EvalSimpleRvalue ge e m a' v := by
  obtain ⟨C, K, r, r', hC, hi, rfl, rfl⟩ := hs
  rcases inert_ctx ha hC rfl with ⟨rfl, -, hid⟩ |
      ⟨rfl, hl, ⟨ty, hrw, hc⟩ | ⟨ty, hrw, hd, hty, hc⟩⟩
  · -- top-level reduction
    rw [hid] at hv ⊢
    cases hi with
    | addrof => cases hv with
      | esr_addrof _ _ _ _ hl => cases hl; exact .esr_val _ _
    | rvalof_decay hd => cases hv with
      | esr_rvalof _ _ _ _ _ _ hl _ _ hdl =>
          cases hl; rw [(derefLoc_decays_eq hd hdl).2]; exact .esr_val _ _
    | sizeof => cases hv; exact .esr_val _ _
    | alignof => cases hv; exact .esr_val _ _
  · -- under `Eaddrof`
    rw [hrw] at hv; rw [hc]
    cases hv with
    | esr_addrof _ _ _ _ hl₁ =>
        cases hi with
        | var_local hx =>
            cases hl₁ with
            | esl_var_local _ _ _ hx' =>
                rw [hx] at hx'; cases hx'; exact .esr_addrof _ _ _ _ (.esl_loc _ _ _ _)
            | esl_var_global _ _ _ hx' => rw [hx] at hx'; cases hx'
        | var_global hx hs =>
            cases hl₁ with
            | esl_var_local _ _ _ hx' => rw [hx] at hx'; cases hx'
            | esl_var_global _ _ _ _ hs' =>
                rw [hs] at hs'; cases hs'; exact .esr_addrof _ _ _ _ (.esl_loc _ _ _ _)
  · -- under `Evalof`
    rw [hrw] at hv; rw [hc]
    cases hv with
    | esr_rvalof _ _ _ _ _ _ hl₁ hty' hvol hdl =>
        cases hi with
        | var_local hx =>
            cases hl₁ with
            | esl_var_local _ _ _ hx' =>
                rw [hx] at hx'; cases hx'
                exact .esr_rvalof _ _ _ _ _ _ (.esl_loc _ _ _ _) hty' hvol hdl
            | esl_var_global _ _ _ hx' => rw [hx] at hx'; cases hx'
        | var_global hx hs =>
            cases hl₁ with
            | esl_var_local _ _ _ hx' => rw [hx] at hx'; cases hx'
            | esl_var_global _ _ _ _ hs' =>
                rw [hs] at hs'; cases hs'
                exact .esr_rvalof _ _ _ _ _ _ (.esl_loc _ _ _ _) hty' hvol hdl

theorem istepN_evalSimple {B : BoundPred} {n : Nat} {a a' : Expr} {m : Mem} {v : Val}
    (ha : Inert B a) (hs : IStepN ge e n a a') (hv : Cstrategy.EvalSimpleRvalue ge e m a v) :
    Cstrategy.EvalSimpleRvalue ge e m a' v := by
  induction hs with
  | zero => exact hv
  | succ h₁ _ ih => exact ih (istep_inert ha h₁) (istep_evalSimple ha h₁ hv)

/-- **Agreement.**  If the Csem inert reduction sequence of an inert r-value
reaches a value, that value is its simple value (in any memory). -/
theorem inert_istepN_eval_eq {B : BoundPred} {n : Nat} {a : Expr} {m : Mem} {v v' : Val}
    {ty : CType} (ha : Inert B a) (hs : IStepN ge e n a (.Eval v' ty))
    (hv : Cstrategy.EvalSimpleRvalue ge e m a v) : v' = v := by
  have := istepN_evalSimple ha hs hv
  cases this; rfl

/-- **Csem evaluation of inert r-values.**  Under `BoundE ge e` an inert
r-value reduces, by at most two inert steps, to a value of its own type, and
that value is its memory-independent simple value. -/
theorem inert_istepN_val {a : Expr} (ha : Inert (BoundE ge e) a) :
    ∃ n v, n ≤ 2 ∧ IStepN ge e n a (.Eval v a.typeof) ∧
      ∀ m, Cstrategy.EvalSimpleRvalue ge e m a v := by
  obtain ⟨v, hv⟩ := inert_evalSimple ha
  have hvar : ∀ {x ty}, BoundE ge e x ty →
      ∃ b, InertRed ge e .LV (.Evar x ty) (.Eloc b Ptrofs.zero .Full ty) := by
    rintro x ty (⟨b, hx⟩ | ⟨hx, b, hs⟩)
    · exact ⟨b, .var_local hx⟩
    · exact ⟨b, .var_global hx hs⟩
  -- a two-step / one-step sequence, its final value agrees with `v`
  suffices h : ∃ n v', n ≤ 2 ∧ IStepN ge e n a (.Eval v' a.typeof) by
    obtain ⟨n, v', hn, hs⟩ := h
    have := inert_istepN_eval_eq ha hs (hv Mem.empty)
    subst this
    exact ⟨n, v', hn, hs, hv⟩
  cases ha with
  | val => exact ⟨0, _, by omega, .zero _⟩
  | sizeof => exact ⟨1, _, by omega, .one ⟨_, _, _, _, .ctx_top _, .sizeof, rfl, rfl⟩⟩
  | alignof => exact ⟨1, _, by omega, .one ⟨_, _, _, _, .ctx_top _, .alignof, rfl, rfl⟩⟩
  | @addrof l ty hl =>
      cases hl with
      | @var x ty' hx =>
          obtain ⟨b, hi⟩ := hvar hx
          exact ⟨2, _, by omega,
            .succ ⟨fun x => .Eaddrof x ty, _, _, _, .ctx_addrof _ _ _ (.ctx_top _), hi, rfl, rfl⟩
              (.one ⟨_, _, _, _, .ctx_top _, .addrof, rfl, rfl⟩)⟩
      | loc => exact ⟨1, _, by omega, .one ⟨_, _, _, _, .ctx_top _, .addrof, rfl, rfl⟩⟩
  | @valof l ty hl hd hty =>
      cases hl with
      | @var x ty' hx =>
          cases hty
          obtain ⟨b, hi⟩ := hvar hx
          exact ⟨2, _, by omega,
            .succ ⟨fun x => .Evalof x _, _, _, _, .ctx_rvalof _ _ _ (.ctx_top _), hi, rfl, rfl⟩
              (.one ⟨_, _, _, _, .ctx_top _, .rvalof_decay hd, rfl, rfl⟩)⟩
      | loc =>
          cases hty
          exact ⟨1, _, by omega, .one ⟨_, _, _, _, .ctx_top _, .rvalof_decay hd, rfl, rfl⟩⟩

/-- An inert l-value head-reduces (at most once, inertly) to the full
location given by its simple evaluation. -/
theorem inertL_red_evalSimple {B : BoundPred} {a a' : Expr} {m : Mem} {b : Block}
    {o : Ptrofs} {bf : Bitfield} (ha : InertL B a) (hi : InertRed ge e .LV a a')
    (hv : Cstrategy.EvalSimpleLvalue ge e m a b o bf) : a' = .Eloc b o .Full a.typeof := by
  cases ha with
  | loc => cases hi
  | var =>
      cases hi with
      | var_local hx =>
          cases hv with
          | esl_var_local _ _ _ hx' => rw [hx] at hx'; cases hx'; rfl
          | esl_var_global _ _ _ hx' => rw [hx] at hx'; cases hx'
      | var_global hx hs =>
          cases hv with
          | esl_var_local _ _ _ hx' => rw [hx] at hx'; cases hx'
          | esl_var_global _ _ _ _ hs' => rw [hs] at hs'; cases hs'; rfl

/-! ## Discipline -/

/-- Inert expressions satisfy the R2 discipline for any binding predicate. -/
theorem inertK_noUnseqR2 {B B' : BoundPred} {K : Kind} {a : Expr} (ha : InertK B K a) :
    NoUnseqR2 B' a := by
  cases K with
  | LV => cases ha <;> trivial
  | RV =>
      cases ha with
      | val | sizeof | alignof => trivial
      | addrof hl | valof hl _ _ => cases hl <;> trivial

theorem inert_noUnseqR2 {B B' : BoundPred} {a : Expr} (ha : Inert B a) : NoUnseqR2 B' a :=
  inertK_noUnseqR2 (K := .RV) ha

/-- Inert expressions contain no call, builtin, assignment or increment at
any context position (they are effect free). -/
theorem inertK_no_effect_at {B : BoundPred} {K K₀ : Kind} {C : Expr → Expr} {r a : Expr}
    (ha : InertK B K₀ a) (hC : Context K K₀ C) (heq : a = C r) :
    VerifierWF.EffectFree r :=
  inertK_effectFree (inertK_context_closed ha hC heq)

end InertSem
end SafeCompCert
