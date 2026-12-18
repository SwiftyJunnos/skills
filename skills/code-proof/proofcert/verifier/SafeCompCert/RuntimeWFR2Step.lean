/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.RuntimeWFR2Expr
import SafeCompCert.RuntimeNonvolatileStep

/-!
# Statement steps, initial states and reachability for the R2 invariant (U4)

Preservation of `StateGood2` by statement steps, establishment at initial
states, and reachability.

The only genuinely new transition is `step_internal_function`: the body of
the callee is converted from its entry obligation (`FunctionEntryGood`,
quantified over every environment `AllocVariables` can build) to the runtime
binding `BoundE ge e` of the freshly allocated environment `e`.  For programs
checked with the R2 discipline this conversion is `EnvBindingR2`
(`functionEntryGood_of_functionGood2`).
-/

namespace SafeCompCert
namespace RuntimeWFR2

open CompCert
open CompCert.Smallstep
open UnorderedR2

/-! ## Statement steps -/

/-- Every statement/control step preserves `StateGood2`. -/
theorem stateGood2_sstep {S : ExtSpec} {ge : CGenv}
    {source target : CState} {trace : Trace}
    (hstep : Sstep S ge source trace target)
    (hsource : StateGood2 ge source) :
    StateGood2 ge target := by
  cases hstep
  case step_ifthenelse_2 b _ =>
    refine ⟨hsource.1, ?_, hsource.2.2.2.2⟩
    cases b
    · exact hsource.2.2.2.1
    · exact hsource.2.2.1
  case step_return_0 e _ _ _ =>
    exact ⟨e, contGood2_callCont hsource.2.2⟩
  case step_return_2 e _ _ _ _ _ =>
    exact ⟨e, contGood2_callCont hsource.2.2⟩
  case step_skip_call e _ _ _ _ =>
    exact ⟨e, hsource.2.2⟩
  case step_expr_switch =>
    exact ⟨hsource.1, selectedSwitchStatement_good2 hsource.2.2.1, hsource.2.2.2⟩
  case step_goto hfind =>
    have h := findLabel_good2 hsource.1 (contGood2_callCont hsource.2.2) hfind
    exact ⟨hsource.1, h.1, h.2⟩
  case step_internal_function e m1 _ hnorepet halloc _ =>
    have hbody := hsource.1 e _ m1 hnorepet halloc
    exact ⟨hbody, hbody, hsource.2 e⟩
  case step_external_function =>
    exact ⟨emptyEnv, hsource emptyEnv⟩
  case step_returnstate =>
    obtain ⟨_, h⟩ := hsource
    exact stateGood2_afterReturn h
  all_goals simp_all [StateGood2, ContGood2, StatementNoUnseqR2]

/-! ## Csem steps -/

/-- A non-stuck Csem transition preserves `StateGood2`, provided internal
functions resolved by function values are entry-good. -/
theorem stateGood2_step_nonstuck {S : ExtSpec} {ge : CGenv}
    (hfun : InternalFunctionsGood2 ge)
    {source target : CState} {trace : Trace}
    (hstep : CompCert.Step S ge source trace target)
    (hsource : StateGood2 ge source)
    (hnonstuck : target ≠ .Stuckstate) :
    StateGood2 ge target := by
  rcases hstep with hestep | hsstep
  · exact stateGood2_estep hfun hestep hsource hnonstuck
  · exact stateGood2_sstep hsstep hsource

/-! ## Initial states -/

/-- Initial states of a `ProgramGood2` program are good. -/
theorem stateGood2_initial {p : CsyntaxProgram} {s : CState}
    (h : ProgramGood2 p) (hinit : InitialState p s) :
    StateGood2 (globalenvC p) s := by
  cases hinit with
  | initial_state_intro b f m0 _ _ hfind _ =>
      cases f with
      | Internal function =>
          exact ⟨functionEntryGood_of_findFunctPtr h hfind, fun _ => trivial⟩
      | External ef args result callingConvention => exact fun _ => trivial

/-! ## Reachability -/

private theorem source_ne_stuckstate_of_star
    {S : ExtSpec} {ge : CGenv}
    {source target : CState} {trace : Trace}
    (hsteps : Star (CompCert.Step S ge) source trace target)
    (htarget : target ≠ .Stuckstate) :
    source ≠ .Stuckstate := by
  intro hsource
  subst source
  cases hsteps with
  | refl => exact htarget rfl
  | step hfirst _ => exact RuntimeNonvolatile.noStep_from_stuckstate hfirst

/-- `StateGood2` holds along every Csem run ending in a non-stuck state. -/
theorem stateGood2_star_nonstuck {S : ExtSpec} {ge : CGenv}
    (hfun : InternalFunctionsGood2 ge)
    {source target : CState} {trace : Trace}
    (hsteps : Star (CompCert.Step S ge) source trace target)
    (hsource : StateGood2 ge source)
    (htarget : target ≠ .Stuckstate) :
    StateGood2 ge target := by
  induction hsteps with
  | refl => exact hsource
  | step hfirst hrest ih =>
      exact ih (stateGood2_step_nonstuck hfun hfirst hsource
        (source_ne_stuckstate_of_star hrest htarget)) htarget

/-- Every non-stuck Csem-reachable state of a `ProgramGood2` program satisfies
`StateGood2`. -/
theorem reachable_nonstuck_good2 {S : ExtSpec} {p : CsyntaxProgram} {s : CState}
    (h : ProgramGood2 p)
    (hreachable : Safety.Reachable (Csem.semantics S p) s)
    (hnonstuck : s ≠ .Stuckstate) :
    StateGood2 (globalenvC p) s := by
  obtain ⟨initial, trace, hinitial, hsteps⟩ := hreachable
  exact stateGood2_star_nonstuck (internalFunctionsGood2_of_programGood2 h)
    hsteps (stateGood2_initial h hinitial) hnonstuck

end RuntimeWFR2
end SafeCompCert
