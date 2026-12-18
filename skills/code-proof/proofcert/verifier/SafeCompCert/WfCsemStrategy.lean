/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.VerifierWF
import SafeCompCert.Safety
import CompCert.Cfrontend.CstrategyProgressFinal

/-!
# `VerifierWF` and the Csem/Cstrategy safety boundary

This file is verifier-specific.  It records the part of the Csem-to-Cstrategy
safety argument that is already justified by the migrated CompCert proof.

The forward safety implication does not need `VerifierWF`: Cstrategy chooses
one of the reductions admitted by Csem, and the existing CompCert development
proves both simulation of that choice and progress of the chosen strategy from
a Csem-safe state.  The converse, under `VerifierWF`, is
`CsemStrategyReflectR2.csemSafe_iff_strategySafe_R2`.

It also defines the old (pre-R2) discipline `NoUnsequencedEffects` (every
operand whose evaluation order C leaves unspecified is effect-free) and proves
that it implies the R2 discipline `UnorderedR2.NoUnseqR2`.  The checker no
longer enforces the old discipline; it is the hypothesis of older lemmas that
the R2 chain reuses.
-/

namespace SafeCompCert
namespace WfCsemStrategy

open CompCert
open CompCert.Smallstep

/-- Whole-program safety for CompCert's deterministic C evaluation strategy. -/
def CstrategySafe (S : ExtSpec) (program : CsyntaxProgram) : Prop :=
  Safety.ProgramSafe (Cstrategy.semantics S program)

/-! ## The old (pre-R2) unordered-operand discipline -/

mutual

/-- Every operand whose order is left unspecified by C is effect-free.

Effects in `&&`, `||`, `?:`, and comma operands are permitted: these
constructors impose their own sequencing. -/
def NoUnsequencedEffects : Expr → Prop
  | .Eval _ _ | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ | .Eloc _ _ _ _ => True
  | .Efield e _ _ | .Evalof e _ | .Ederef e _ | .Eaddrof e _
  | .Eunop _ e _ | .Ecast e _ | .Eparen e _ _ => NoUnsequencedEffects e
  | .Ebinop _ e₁ e₂ _ | .Eassign e₁ e₂ _ =>
      VerifierWF.EffectFree e₁ ∧ VerifierWF.EffectFree e₂ ∧
        NoUnsequencedEffects e₁ ∧ NoUnsequencedEffects e₂
  | .Eassignop _ e₁ e₂ _ _ =>
      VerifierWF.EffectFree e₁ ∧ VerifierWF.EffectFree e₂ ∧
        NoUnsequencedEffects e₁ ∧ NoUnsequencedEffects e₂
  | .Epostincr _ e _ =>
      VerifierWF.EffectFree e ∧ NoUnsequencedEffects e
  | .Ecall callee args _ =>
      VerifierWF.EffectFree callee ∧ VerifierWF.EffectFreeList args ∧
        NoUnsequencedEffects callee ∧ NoUnsequencedEffectsList args
  | .Ebuiltin _ _ args _ =>
      VerifierWF.EffectFreeList args ∧ NoUnsequencedEffectsList args
  | .Eseqand e₁ e₂ _ | .Eseqor e₁ e₂ _ | .Ecomma e₁ e₂ _ =>
      NoUnsequencedEffects e₁ ∧ NoUnsequencedEffects e₂
  | .Econdition e₁ e₂ e₃ _ =>
      NoUnsequencedEffects e₁ ∧ NoUnsequencedEffects e₂ ∧
        NoUnsequencedEffects e₃

/-- List counterpart of `NoUnsequencedEffects`. -/
def NoUnsequencedEffectsList : Exprlist → Prop
  | .Enil => True
  | .Econs e es => NoUnsequencedEffects e ∧ NoUnsequencedEffectsList es

end

mutual

/-- An entirely effect-free expression has, in particular, no effects in an
unordered operand position. -/
theorem effectFree_noUnsequenced {e : Expr}
    (h : VerifierWF.EffectFree e) : NoUnsequencedEffects e := by
  fun_induction VerifierWF.effectFreeExpr e
  <;> simp_all [VerifierWF.EffectFree, VerifierWF.effectFreeExpr,
    NoUnsequencedEffects]

/-- List counterpart of `effectFree_noUnsequenced`. -/
theorem effectFreeList_noUnsequenced {es : Exprlist}
    (h : VerifierWF.EffectFreeList es) : NoUnsequencedEffectsList es := by
  fun_induction VerifierWF.effectFreeExprlist es
  case case1 => trivial
  case case2 e es ih =>
    have hpure : VerifierWF.effectFreeExpr e = true ∧
        VerifierWF.effectFreeExprlist es = true := by
      simpa [VerifierWF.EffectFreeList, VerifierWF.effectFreeExprlist] using h
    exact ⟨effectFree_noUnsequenced hpure.1, ih hpure.2⟩

end

/-! ## Statements -/

mutual

def StatementNoUnsequencedEffects : Statement → Prop
  | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => True
  | .Sdo e => NoUnsequencedEffects e
  | .Ssequence first second =>
      StatementNoUnsequencedEffects first ∧ StatementNoUnsequencedEffects second
  | .Sifthenelse condition yes no =>
      NoUnsequencedEffects condition ∧ StatementNoUnsequencedEffects yes ∧
        StatementNoUnsequencedEffects no
  | .Swhile condition body | .Sdowhile condition body =>
      NoUnsequencedEffects condition ∧ StatementNoUnsequencedEffects body
  | .Sfor init condition increment body =>
      StatementNoUnsequencedEffects init ∧ NoUnsequencedEffects condition ∧
        StatementNoUnsequencedEffects increment ∧ StatementNoUnsequencedEffects body
  | .Sreturn none => True
  | .Sreturn (some result) => NoUnsequencedEffects result
  | .Sswitch selector cases =>
      NoUnsequencedEffects selector ∧ LabeledNoUnsequencedEffects cases
  | .Slabel _ body => StatementNoUnsequencedEffects body

def LabeledNoUnsequencedEffects : LabeledStatements → Prop
  | .LSnil => True
  | .LScons _ statement rest =>
      StatementNoUnsequencedEffects statement ∧ LabeledNoUnsequencedEffects rest

end


/-- Program-level form of the old discipline.  The R2 checker no longer
enforces it (`VerifierWF.Wf` gives `UnorderedR2.ProgramNoUnseqR2` instead);
it is kept as the hypothesis of the old-discipline lemmas still reused by the
R2 chain. -/
def ProgramNoUnsequencedEffects (program : CsyntaxProgram) : Prop :=
  ∀ id function,
    (id, Globdef.Gfun (CFundef.Internal function)) ∈ program.progDefs →
      StatementNoUnsequencedEffects function.fnBody

/-! ## Safety of the selected strategy -/

/-- A strategy state that can progress can also progress in Csem.  The final
states are identical; a strategy transition expands to a nonempty sequence of
Csem transitions, whose first transition is enough here. -/
theorem strategyProgress_implies_csemProgress
    {S : ExtSpec} {program : CsyntaxProgram} {state : CState} :
    Safety.Progress (Cstrategy.semantics S program) state →
      Safety.Progress (Csem.semantics S program) state := by
  rintro (⟨result, hfinal⟩ | ⟨trace, next, hstep⟩)
  · exact .inl ⟨result, hfinal⟩
  · right
    cases CstrategyStuckProof.stepSimulation hstep with
    | left first rest => exact ⟨_, _, first⟩

/-- Strategy safety already establishes Csem progress for every state reached
by the chosen strategy.  The converse whole-program theorem must extend this
fact to the additional intermediate states reachable only through other Csem
evaluation orders. -/
theorem csemProgress_of_strategyReachable
    {S : ExtSpec} {program : CsyntaxProgram} {state : CState}
    (hsafe : CstrategySafe S program)
    (hreachable : Safety.Reachable (Cstrategy.semantics S program) state) :
    Safety.Progress (Csem.semantics S program) state :=
  strategyProgress_implies_csemProgress
    ((Safety.programSafe_iff_reachable_progress
      (Cstrategy.semantics S program)).mp hsafe state hreachable)

/-- Every Cstrategy execution is simulated by Csem and every Csem-safe state
can make the strategy-selected step.  Consequently whole-program Csem safety
implies whole-program Cstrategy safety.  This result is stronger than the
verifier needs: `VerifierWF` is not required in this direction. -/
theorem csemSafe_implies_cstrategySafe
    (S : ExtSpec) (program : CsyntaxProgram) :
    Safety.CsemSafe S program → CstrategySafe S program := by
  intro hsafe initial hinitial
  let sim := CstrategyProgressFinal.strategySimulation S program
  have hsource : (Csem.semantics S program).SafeAlong initial :=
    hsafe initial hinitial
  intro trace target hsteps
  obtain ⟨index, source, sourceSteps, matched⟩ :=
    sim.simulateStar (i := ()) hsteps rfl hsource
  exact sim.safe matched (hsource trace source sourceSteps)

/-- The same implication with the verifier's accepted-source hypothesis in
the public shape expected by the first transformation pass. -/
theorem wf_csemSafe_implies_cstrategySafe
    {firstUnused : Ident} {S : ExtSpec} {program : CsyntaxProgram}
    (_hwf : VerifierWF.Wf firstUnused program) :
    Safety.CsemSafe S program → CstrategySafe S program :=
  WfCsemStrategy.csemSafe_implies_cstrategySafe S program

/-- Immediate Csem stuckness implies immediate strategy stuckness.  Any
strategy transition would expand to a nonempty Csem execution, while the two
semantics use the same final-state predicate. -/
theorem csemStuck_implies_cstrategyStuck
    {S : ExtSpec} {program : CsyntaxProgram} {state : CState} :
    Safety.Stuck (Csem.semantics S program) state →
      Safety.Stuck (Cstrategy.semantics S program) state := by
  rintro ⟨hnostep, hnotfinal⟩
  constructor
  · intro trace next hstrategyStep
    cases CstrategyStuckProof.stepSimulation hstrategyStep with
    | left first rest => exact hnostep _ _ first
  · exact hnotfinal

end WfCsemStrategy
end SafeCompCert

/-! ## The old discipline implies the R2 discipline -/

namespace SafeCompCert
namespace UnorderedR2

open CompCert
open VerifierWF

private theorem noUnseqR2_of_noUnsequenced_aux {B : BoundPred} :
    (∀ e : Expr, WfCsemStrategy.NoUnsequencedEffects e → NoUnseqR2 B e) ∧
    (∀ es : Exprlist, WfCsemStrategy.NoUnsequencedEffectsList es → NoUnseqR2List B es) := by
  have hcall : ∀ (f : Expr) (args : Exprlist), EffectFree f → EffectFreeList args →
      UnordArgs B ((.RV, f) :: rvOperands args) := by
    intro f args hf hargs
    refine unordArgs_of_effectFree fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hf
    · exact effectFree_of_mem_rvOperands hargs p hp
  have hE : ∀ e : Expr, WfCsemStrategy.NoUnsequencedEffects e → NoUnseqR2 B e := by
    intro e
    induction e using Expr.rec
      (motive_2 := fun es => WfCsemStrategy.NoUnsequencedEffectsList es →
        NoUnseqR2List B es) with
    | Ebinop _ a b _ iha ihb =>
        intro h; exact ⟨.inl ⟨h.1, h.2.1⟩, iha h.2.2.1, ihb h.2.2.2⟩
    | Eassign l r _ ihl ihr =>
        intro h; exact ⟨.inl ⟨h.1, h.2.1⟩, ihl h.2.2.1, ihr h.2.2.2⟩
    | Eassignop _ l r _ _ ihl ihr =>
        intro h; exact ⟨.inl ⟨h.1, h.2.1⟩, ihl h.2.2.1, ihr h.2.2.2⟩
    | Ecall f args _ ihf iha =>
        intro h; exact ⟨hcall f args h.1 h.2.1, ihf h.2.2.1, iha h.2.2.2⟩
    | Ebuiltin _ _ args _ iha =>
        intro h; exact ⟨unordArgs_of_effectFree (effectFree_of_mem_rvOperands h.1), iha h.2⟩
    | _ => simp_all [NoUnseqR2, NoUnseqR2List, WfCsemStrategy.NoUnsequencedEffects,
        WfCsemStrategy.NoUnsequencedEffectsList]
  refine ⟨hE, fun es h => ?_⟩
  induction es using Exprlist.rec (motive_1 := fun _ => True) with
  | Enil => trivial
  | Econs a as _ ih => exact ⟨hE a h.1, ih h.2⟩
  | _ => trivial

theorem noUnseqR2_of_noUnsequenced {B : BoundPred} {e : Expr} :
    WfCsemStrategy.NoUnsequencedEffects e → NoUnseqR2 B e :=
  noUnseqR2_of_noUnsequenced_aux.1 e

theorem noUnseqR2List_of_noUnsequenced {B : BoundPred} {es : Exprlist} :
    WfCsemStrategy.NoUnsequencedEffectsList es → NoUnseqR2List B es :=
  noUnseqR2_of_noUnsequenced_aux.2 es

theorem statementNoUnseqR2_of_noUnsequenced {B : BoundPred} {s : Statement} :
    WfCsemStrategy.StatementNoUnsequencedEffects s → StatementNoUnseqR2 B s := by
  induction s using Statement.rec
    (motive_2 := fun ls => WfCsemStrategy.LabeledNoUnsequencedEffects ls →
      LabeledNoUnseqR2 B ls) with
  | Sreturn r =>
      cases r with
      | none => intro _; trivial
      | some r => exact noUnseqR2_of_noUnsequenced
  | _ => simp_all [StatementNoUnseqR2, LabeledNoUnseqR2,
      WfCsemStrategy.StatementNoUnsequencedEffects,
      WfCsemStrategy.LabeledNoUnsequencedEffects, noUnseqR2_of_noUnsequenced]

theorem programNoUnseqR2_of_program {p : CsyntaxProgram} :
    WfCsemStrategy.ProgramNoUnsequencedEffects p → ProgramNoUnseqR2 p :=
  fun h id f hmem => statementNoUnseqR2_of_noUnsequenced (h id f hmem)

end UnorderedR2
end SafeCompCert
