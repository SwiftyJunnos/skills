/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.NonvolatileCsem
import SafeCompCert.RuntimeNonvolatile
import SafeCompCert.Safety

/-!
# Preservation of runtime non-volatility by Csem
-/

namespace SafeCompCert
namespace RuntimeNonvolatile

open CompCert
open CompCert.Smallstep
open VerifierWFProofs

/-- Every non-stuck Csem expression transition preserves the runtime
non-volatility invariant. -/
theorem estep_preserves_nonstuck
    {S : ExtSpec} {program : CsyntaxProgram}
    (hprogram : ProgramNonvolatile program)
    {source target : CState} {trace : Trace}
    (hstep : Estep S (globalenvC program) source trace target)
    (hsource : StateNonvolatile source)
    (hnonstuck : target ≠ .Stuckstate) :
    StateNonvolatile target := by
  cases hstep with
  | step_lred context function before k environment memory after afterMemory
      hred hcontext =>
      exact ⟨hsource.1,
        NonvolatileCsem.lred_context_preserves_nonvolatile
          hcontext hsource.2.1 hred,
        hsource.2.2⟩
  | step_rred context function before k environment memory stepTrace after afterMemory
      hred hcontext =>
      exact ⟨hsource.1,
        NonvolatileCsem.rred_context_preserves_nonvolatile
          hcontext hsource.2.1 hred,
        hsource.2.2⟩
  | step_call context caller call k environment memory fd args ty hcall hcontext =>
      have hcallExpression : NonvolatileExpr call :=
        NonvolatileCsem.nonvolatile_of_context hcontext call hsource.2.1
      have hresultType : VerifierWF.TypeNonvolatile ty := by
        rw [← PureCsem.callred_typeof hcall]
        exact NonvolatileCsem.typeof_nonvolatile hcallExpression
      have hcallCont : ContNonvolatile
          (.Kcall caller environment context ty k) := by
        refine ⟨hsource.1, ?_, hsource.2.2⟩
        intro result
        apply NonvolatileCsem.nonvolatile_context_replace hcontext hsource.2.1
        simpa [NonvolatileExpr] using hresultType
      cases fd with
      | External => exact hcallCont
      | Internal function =>
          refine ⟨?_, hcallCont⟩
          cases hcall
          rename_i value functionType argumentTypes resultType callingConvention
            expressions hclassify hfind htype hcast
          exact functionNonvolatile_of_findFunct hprogram hfind
  | step_stuck context function expression k environment memory kind hcontext hstuck =>
      exact False.elim (hnonstuck rfl)

/-- A non-stuck full Csem transition preserves runtime non-volatility. -/
theorem step_preserves_nonstuck
    {S : ExtSpec} {program : CsyntaxProgram}
    (hprogram : ProgramNonvolatile program)
    {source target : CState} {trace : Trace}
    (hstep : CompCert.Step S (globalenvC program) source trace target)
    (hsource : StateNonvolatile source)
    (hnonstuck : target ≠ .Stuckstate) :
    StateNonvolatile target := by
  rcases hstep with hestep | hsstep
  · exact estep_preserves_nonstuck hprogram hestep hsource hnonstuck
  · exact sstep_preserves (internalFunctionsNonvolatile_globalenv hprogram)
      hsstep hsource

/-- Csem has no transition out of its distinguished stuck state. -/
theorem noStep_from_stuckstate
    {S : ExtSpec} {ge : CGenv} {trace : Trace} {target : CState} :
    ¬ CompCert.Step S ge .Stuckstate trace target := by
  intro hstep
  rcases hstep with hestep | hsstep
  · cases hestep
  · cases hsstep

private theorem star_source_ne_stuckstate
    {step : CState → Trace → CState → Prop}
    (hnostep : ∀ {trace target}, ¬ step .Stuckstate trace target)
    {source target : CState} {trace : Trace}
    (hsteps : Star step source trace target)
    (htarget : target ≠ .Stuckstate) : source ≠ .Stuckstate := by
  intro hsource
  subst source
  cases hsteps with
  | refl => exact htarget rfl
  | step hfirst => exact hnostep hfirst

private theorem stateNonvolatile_of_star_nonstuck
    {step : CState → Trace → CState → Prop}
    (hnostep : ∀ {trace target}, ¬ step .Stuckstate trace target)
    (hpreserve : ∀ {source trace target},
      step source trace target → StateNonvolatile source →
        target ≠ .Stuckstate → StateNonvolatile target)
    {source target : CState} {trace : Trace}
    (hsteps : Star step source trace target)
    (hsource : StateNonvolatile source)
    (htarget : target ≠ .Stuckstate) : StateNonvolatile target := by
  induction hsteps with
  | refl => exact hsource
  | step hfirst hrest ih =>
      have hmiddle : _ ≠ CState.Stuckstate :=
        star_source_ne_stuckstate hnostep hrest htarget
      exact ih (hpreserve hfirst hsource hmiddle) htarget

/-- Every non-stuck Csem-reachable state of a source accepted by `VerifierWF`
satisfies the complete runtime non-volatility invariant. -/
theorem reachable_nonstuck_nonvolatile
    {firstUnused : Ident} {S : ExtSpec} {program : CsyntaxProgram}
    {state : CState}
    (hwf : VerifierWF.Wf firstUnused program)
    (hreachable : Safety.Reachable (Csem.semantics S program) state)
    (hnonstuck : state ≠ .Stuckstate) : StateNonvolatile state := by
  have hprogram : ProgramNonvolatile program := wf_nonvolatile hwf
  obtain ⟨initial, trace, hinitial, hsteps⟩ := hreachable
  exact stateNonvolatile_of_star_nonstuck
    (hnostep := noStep_from_stuckstate)
    (hpreserve := step_preserves_nonstuck hprogram)
    hsteps (initialState_nonvolatile hprogram hinitial) hnonstuck

end RuntimeNonvolatile
end SafeCompCert
