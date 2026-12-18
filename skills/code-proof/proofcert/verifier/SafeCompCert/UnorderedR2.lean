/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.VerifierWFCore
import CompCert.Cfrontend.Cstrategy

/-!
# R2 unordered-operand discipline: frozen definitions (U0a)

R2 relaxes the verifier's `unorderedEffect` check.  In every node whose
operands C evaluates in an unspecified order (`Ebinop`, `Eassign`,
`Eassignop`, `Ecall`, `Ebuiltin`), at most one operand may have side effects,
and every other operand must then be *inert*:

* a value, `sizeof` or `alignof`;
* the address `&l` of an inert l-value;
* the r-value use of an inert l-value whose type *decays*
  (`InertDebt.decays`: `By_reference` / `By_copy` access only; scalar
  `By_value` reads are deliberately **not** inert, so `y + f()` is rejected);

where an inert l-value is a bound variable `Evar x ty` (`B x ty`) or an
already-located runtime `Eloc _ _ .Full _`.

Inert operands never read memory, never fault and never emit events (their
reductions are `InertDebt.InertRed`).  The binding predicate `B` is static
(`BoundS p f`: declared local, or a non-shadowed global name) for source
programs and dynamic (`BoundE ge e`: exactly the premises of the two Csem
`Evar` rules) at runtime; `EnvMatches f e` relates the two at function entry.

This file is the interface consumed by the other R2 units.  It only depends
on the core vocabulary `SafeCompCert.VerifierWFCore`, so that the executable
check `VerifierWFUnordered.checkUnorderedProgram` can be run by
`VerifierWF.checkProgram`; `VerifierWF.Wf` yields `ProgramNoUnseqR2`
(`wf_noUnseqR2`, in `SafeCompCert.VerifierWF`).
-/

namespace SafeCompCert
namespace UnorderedR2

open CompCert
open VerifierWF
open InertDebt (decays)

/-- Binding predicate: `B x ty` means `Evar x ty` resolves. -/
abbrev BoundPred := Ident → CType → Prop

/-! ## Inert operands -/

/-- Inert l-values: bound variables and runtime full locations. -/
inductive InertL (B : BoundPred) : Expr → Prop where
  | var {x : Ident} {ty : CType} : B x ty → InertL B (.Evar x ty)
  | loc {b : Block} {o : Ptrofs} {ty : CType} : InertL B (.Eloc b o .Full ty)

/-- Inert r-values: constants, addresses of inert l-values, and decaying
(array / function / struct / union) r-value uses of inert l-values. -/
inductive Inert (B : BoundPred) : Expr → Prop where
  | val {v : Val} {ty : CType} : Inert B (.Eval v ty)
  | sizeof {t ty : CType} : Inert B (.Esizeof t ty)
  | alignof {t ty : CType} : Inert B (.Ealignof t ty)
  | addrof {l : Expr} {ty : CType} : InertL B l → Inert B (.Eaddrof l ty)
  | valof {l : Expr} {ty : CType} : InertL B l → decays ty = true → l.typeof = ty →
      Inert B (.Evalof l ty)

/-- Kind-indexed inertness. -/
def InertK (B : BoundPred) : Kind → Expr → Prop
  | .LV, e => InertL B e
  | .RV, e => Inert B e

/-- Symmetric pairwise compatibility of two unordered operands. -/
def Unord2 (B : BoundPred) (k₁ : Kind) (e₁ : Expr) (k₂ : Kind) (e₂ : Expr) : Prop :=
  (EffectFree e₁ ∧ EffectFree e₂) ∨ InertK B k₁ e₁ ∨ InertK B k₂ e₂

/-- Pairwise compatibility over an operand list (callee :: args, or builtin
args). -/
def UnordArgs (B : BoundPred) : List (Kind × Expr) → Prop
  | [] => True
  | (k, e) :: rest => (∀ p ∈ rest, Unord2 B k e p.1 p.2) ∧ UnordArgs B rest

/-- The expressions of an `Exprlist`, in order (the port has no
`Exprlist.toList`). -/
def exprlistToList : Exprlist → List Expr
  | .Enil => []
  | .Econs e es => e :: exprlistToList es

/-- The r-value operands of an argument list. -/
abbrev rvOperands (args : Exprlist) : List (Kind × Expr) :=
  (exprlistToList args).map (fun a => (.RV, a))

/-! ## The R2 predicate -/

mutual

/-- R2 discipline: in every unordered node, the operands are pairwise
`Unord2`-compatible. -/
def NoUnseqR2 (B : BoundPred) : Expr → Prop
  | .Eval _ _ | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ | .Eloc _ _ _ _ => True
  | .Efield e _ _ | .Evalof e _ | .Ederef e _ | .Eaddrof e _
  | .Eunop _ e _ | .Ecast e _ | .Eparen e _ _ => NoUnseqR2 B e
  | .Ebinop _ a b _ =>
      Unord2 B .RV a .RV b ∧ NoUnseqR2 B a ∧ NoUnseqR2 B b
  | .Eassign l r _ | .Eassignop _ l r _ _ =>
      Unord2 B .LV l .RV r ∧ NoUnseqR2 B l ∧ NoUnseqR2 B r
  | .Epostincr _ l _ => EffectFree l ∧ NoUnseqR2 B l
  | .Ecall f args _ =>
      UnordArgs B ((.RV, f) :: rvOperands args) ∧ NoUnseqR2 B f ∧ NoUnseqR2List B args
  | .Ebuiltin _ _ args _ =>
      UnordArgs B (rvOperands args) ∧ NoUnseqR2List B args
  | .Eseqand a b _ | .Eseqor a b _ | .Ecomma a b _ => NoUnseqR2 B a ∧ NoUnseqR2 B b
  | .Econdition a b c _ => NoUnseqR2 B a ∧ NoUnseqR2 B b ∧ NoUnseqR2 B c

/-- List counterpart of `NoUnseqR2`. -/
def NoUnseqR2List (B : BoundPred) : Exprlist → Prop
  | .Enil => True
  | .Econs e es => NoUnseqR2 B e ∧ NoUnseqR2List B es

end

mutual

/-- Statement counterpart of `NoUnseqR2` (structural). -/
def StatementNoUnseqR2 (B : BoundPred) : Statement → Prop
  | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => True
  | .Sdo e => NoUnseqR2 B e
  | .Ssequence s₁ s₂ => StatementNoUnseqR2 B s₁ ∧ StatementNoUnseqR2 B s₂
  | .Sifthenelse c s₁ s₂ =>
      NoUnseqR2 B c ∧ StatementNoUnseqR2 B s₁ ∧ StatementNoUnseqR2 B s₂
  | .Swhile c s | .Sdowhile c s => NoUnseqR2 B c ∧ StatementNoUnseqR2 B s
  | .Sfor s₁ c s₂ s₃ =>
      StatementNoUnseqR2 B s₁ ∧ NoUnseqR2 B c ∧
        StatementNoUnseqR2 B s₂ ∧ StatementNoUnseqR2 B s₃
  | .Sreturn none => True
  | .Sreturn (some r) => NoUnseqR2 B r
  | .Sswitch c ls => NoUnseqR2 B c ∧ LabeledNoUnseqR2 B ls
  | .Slabel _ s => StatementNoUnseqR2 B s

/-- Labeled-statements counterpart of `NoUnseqR2` (structural). -/
def LabeledNoUnseqR2 (B : BoundPred) : LabeledStatements → Prop
  | .LSnil => True
  | .LScons _ s ls => StatementNoUnseqR2 B s ∧ LabeledNoUnseqR2 B ls

end

/-! ## Binding predicates -/

/-- Local names of a function with their declared types (the list allocated by
`step_internal_function`). -/
abbrev localVars (f : Function) : List (Ident × CType) := f.fnParams ++ f.fnVars

/-- Static binding (checked syntactically): a declared local with its declared
type, or a name that is not a local and is defined by the program (locals
shadow globals, as in the Csem `Evar` rules). -/
def BoundS (p : CsyntaxProgram) (f : Function) : BoundPred := fun x ty =>
  (x, ty) ∈ localVars f ∨
  (x ∉ (localVars f).map Prod.fst ∧ x ∈ p.progDefs.map Prod.fst)

/-- Runtime binding = exactly the premises of the two Csem `Evar` rules
(`red_var_local`, `red_var_global`). -/
def BoundE (ge : CGenv) (e : CEnv) : BoundPred := fun x ty =>
  (∃ b, e.get x = some (b, ty)) ∨
  (e.get x = none ∧ ∃ b, Genv.findSymbol ge.genvGenv x = some b)

/-- The runtime environment `e` of an activation of `f` binds exactly the
locals of `f`, each with its declared type:

* every `(x, ty) ∈ f.fnParams ++ f.fnVars` is bound in `e` with type `ty`;
* every binding of `e` is such a declared pair.

This is what `AllocVariables ge emptyEnv m (f.fnParams ++ f.fnVars) e m'`
establishes when the local names are pairwise distinct (U2,
`envMatches_of_alloc`), and what turns `BoundS p f` into
`BoundE (globalenvC p) e` (U2, `boundS_boundE`): the second clause gives
`e.get x = none` for a non-local name. -/
def EnvMatches (f : Function) (e : CEnv) : Prop :=
  (∀ x ty, (x, ty) ∈ localVars f → ∃ b, e.get x = some (b, ty)) ∧
  (∀ x b ty, e.get x = some (b, ty) → (x, ty) ∈ localVars f)

/-- Program-level R2 property: every internal function body satisfies the R2
discipline w.r.t. its static scope. -/
def ProgramNoUnseqR2 (p : CsyntaxProgram) : Prop :=
  ∀ id f, (id, Globdef.Gfun (CFundef.Internal f)) ∈ p.progDefs →
    StatementNoUnseqR2 (BoundS p f) f.fnBody

/-! ## Inertness facts -/

theorem inertL_effectFree {B : BoundPred} {e : Expr} (h : InertL B e) : EffectFree e := by
  cases h <;> rfl

theorem inert_effectFree {B : BoundPred} {e : Expr} (h : Inert B e) : EffectFree e := by
  cases h with
  | val | sizeof | alignof => rfl
  | addrof hl => simpa [EffectFree, effectFreeExpr] using inertL_effectFree hl
  | valof hl _ _ => simpa [EffectFree, effectFreeExpr] using inertL_effectFree hl

theorem inertK_effectFree {B : BoundPred} {k : Kind} {e : Expr} (h : InertK B k e) :
    EffectFree e := by
  cases k
  · exact inertL_effectFree h
  · exact inert_effectFree h

/-- A decaying type is never a volatile access. -/
theorem typeIsVolatile_of_decays {ty : CType} (h : decays ty = true) :
    typeIsVolatile ty = false := by
  unfold decays at h
  unfold typeIsVolatile
  split at h <;> simp_all

theorem inertL_simple {B : BoundPred} {e : Expr} (h : InertL B e) : Cstrategy.Simple e = true := by
  cases h <;> simp [Cstrategy.Simple]

theorem inert_simple {B : BoundPred} {e : Expr} (h : Inert B e) : Cstrategy.Simple e = true := by
  cases h with
  | val | sizeof | alignof => simp [Cstrategy.Simple]
  | addrof hl => simpa [Cstrategy.Simple] using inertL_simple hl
  | valof hl hd hty =>
      simp [Cstrategy.Simple, inertL_simple hl, hty, typeIsVolatile_of_decays hd]

theorem inertK_simple {B : BoundPred} {k : Kind} {e : Expr} (h : InertK B k e) :
    Cstrategy.Simple e = true := by
  cases k
  · exact inertL_simple h
  · exact inert_simple h

theorem unord2_comm {B : BoundPred} {k₁ k₂ : Kind} {e₁ e₂ : Expr} :
    Unord2 B k₁ e₁ k₂ e₂ ↔ Unord2 B k₂ e₂ k₁ e₁ := by
  unfold Unord2; constructor <;> (intro h; rcases h with ⟨h₁, h₂⟩ | h | h <;> simp_all)

/-! ## Monotonicity in the binding predicate -/

section Mono

variable {B B' : BoundPred} (hB : ∀ x ty, B x ty → B' x ty)
include hB

theorem inertL_mono {e : Expr} (h : InertL B e) : InertL B' e := by
  cases h with
  | var hx => exact .var (hB _ _ hx)
  | loc => exact .loc

theorem inert_mono {e : Expr} (h : Inert B e) : Inert B' e := by
  cases h with
  | val => exact .val
  | sizeof => exact .sizeof
  | alignof => exact .alignof
  | addrof hl => exact .addrof (inertL_mono hB hl)
  | valof hl hd hty => exact .valof (inertL_mono hB hl) hd hty

theorem inertK_mono {k : Kind} {e : Expr} (h : InertK B k e) : InertK B' k e := by
  cases k
  · exact inertL_mono hB h
  · exact inert_mono hB h

theorem unord2_mono {k₁ k₂ : Kind} {e₁ e₂ : Expr} (h : Unord2 B k₁ e₁ k₂ e₂) :
    Unord2 B' k₁ e₁ k₂ e₂ := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl (inertK_mono hB h))
  · exact .inr (.inr (inertK_mono hB h))

theorem unordArgs_mono {ops : List (Kind × Expr)} (h : UnordArgs B ops) : UnordArgs B' ops := by
  induction ops with
  | nil => trivial
  | cons op rest ih =>
      obtain ⟨k, e⟩ := op
      exact ⟨fun p hp => unord2_mono hB (h.1 p hp), ih h.2⟩

omit hB in
private theorem noUnseqR2_mono_aux (hB : ∀ x ty, B x ty → B' x ty) :
    (∀ e : Expr, NoUnseqR2 B e → NoUnseqR2 B' e) ∧
    (∀ es : Exprlist, NoUnseqR2List B es → NoUnseqR2List B' es) := by
  have hE : ∀ e : Expr, NoUnseqR2 B e → NoUnseqR2 B' e := by
    intro e
    induction e using Expr.rec
      (motive_2 := fun es => NoUnseqR2List B es → NoUnseqR2List B' es) with
    | Ebinop _ a b _ iha ihb =>
        intro h; exact ⟨unord2_mono hB h.1, iha h.2.1, ihb h.2.2⟩
    | Eassign l r _ ihl ihr =>
        intro h; exact ⟨unord2_mono hB h.1, ihl h.2.1, ihr h.2.2⟩
    | Eassignop _ l r _ _ ihl ihr =>
        intro h; exact ⟨unord2_mono hB h.1, ihl h.2.1, ihr h.2.2⟩
    | Ecall f args _ ihf iha =>
        intro h; exact ⟨unordArgs_mono hB h.1, ihf h.2.1, iha h.2.2⟩
    | Ebuiltin _ _ args _ iha =>
        intro h; exact ⟨unordArgs_mono hB h.1, iha h.2⟩
    | _ => simp_all [NoUnseqR2, NoUnseqR2List]
  refine ⟨hE, fun es h => ?_⟩
  induction es using Exprlist.rec (motive_1 := fun _ => True) with
  | Enil => trivial
  | Econs a as _ ih => exact ⟨hE a h.1, ih h.2⟩
  | _ => trivial

theorem noUnseqR2_mono {e : Expr} : NoUnseqR2 B e → NoUnseqR2 B' e :=
  (noUnseqR2_mono_aux hB).1 e

theorem noUnseqR2List_mono {es : Exprlist} : NoUnseqR2List B es → NoUnseqR2List B' es :=
  (noUnseqR2_mono_aux hB).2 es

theorem statementNoUnseqR2_mono {s : Statement} :
    StatementNoUnseqR2 B s → StatementNoUnseqR2 B' s := by
  induction s using Statement.rec
    (motive_2 := fun ls => LabeledNoUnseqR2 B ls → LabeledNoUnseqR2 B' ls) with
  | Sreturn r =>
      cases r with
      | none => intro _; trivial
      | some r => exact noUnseqR2_mono hB
  | _ => simp_all [StatementNoUnseqR2, LabeledNoUnseqR2, noUnseqR2_mono hB]

theorem labeledNoUnseqR2_mono {ls : LabeledStatements} :
    LabeledNoUnseqR2 B ls → LabeledNoUnseqR2 B' ls := by
  induction ls using LabeledStatements.rec
    (motive_1 := fun _ => True) with
  | LSnil => intro _; trivial
  | LScons _ s ls _ ih =>
      intro h; exact ⟨statementNoUnseqR2_mono hB h.1, ih h.2⟩
  | _ => trivial

end Mono

/-! ## Effect-free operand lists -/

theorem unordArgs_of_effectFree {B : BoundPred} {ops : List (Kind × Expr)}
    (h : ∀ p ∈ ops, EffectFree p.2) : UnordArgs B ops := by
  induction ops with
  | nil => trivial
  | cons op rest ih =>
      obtain ⟨k, e⟩ := op
      refine ⟨fun p hp => .inl ⟨h _ (List.mem_cons_self ..), h p (List.mem_cons_of_mem _ hp)⟩,
        ih fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

theorem effectFree_of_mem_rvOperands {args : Exprlist} (h : EffectFreeList args) :
    ∀ p ∈ rvOperands args, EffectFree p.2 := by
  induction args using Exprlist.rec (motive_1 := fun _ => True) with
  | Enil => simp [rvOperands, exprlistToList]
  | Econs a as _ ih =>
      have h' : effectFreeExpr a = true ∧ effectFreeExprlist as = true := by
        simpa [EffectFreeList, effectFreeExprlist] using h
      intro p hp
      simp only [rvOperands, exprlistToList, List.map_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h'.1
      · exact ih h'.2 p hp
  | _ => trivial

end UnorderedR2
end SafeCompCert
