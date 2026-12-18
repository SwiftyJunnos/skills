/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.RuntimeWFR2Step
import SafeCompCert.RuntimeNonvolatileStep

/-!
# Combined R2 runtime invariant (U4)

The runtime invariant of verifier-accepted programs: the ordering half is the
R2 discipline
`RuntimeWFR2.StateGood2 ge` (stated w.r.t. the runtime binding `BoundE ge e`
of each activation), the non-volatility half is
`RuntimeNonvolatile.StateNonvolatile`.

* `*_of_program` variants: the invariant from the program-level R2
  property `ProgramGood2 p` (obtained from `ProgramNoUnseqR2 p` plus
  `ProgramBoundSPos p` by `programGood2_of_programNoUnseqR2`) and
  `ProgramNonvolatile p`;
* `stateInvariant2_initial` / `stateInvariant2_step` /
  `reachable_nonstuck_invariant2`: the invariant for verifier-accepted
  programs (`Wf`), through `wf_programGood2` (the R2 check
  `checkUnorderedProgram` and identifier positivity).
-/

namespace SafeCompCert
namespace RuntimeInvariantR2

open CompCert
open UnorderedR2
open RuntimeWFR2

/-- Runtime syntax obeys the R2 ordering discipline (w.r.t. the runtime
binding of each activation) and the recursive non-volatility discipline. -/
structure StateInvariant2 (ge : CGenv) (state : CState) : Prop where
  ordering : StateGood2 ge state
  nonvolatile : RuntimeNonvolatile.StateNonvolatile state

namespace StateInvariant2

theorem notStuck {ge : CGenv} {state : CState} (h : StateInvariant2 ge state) :
    state ≠ .Stuckstate :=
  h.nonvolatile.notStuck

end StateInvariant2

/-! ## From program-level properties -/

theorem stateInvariant2_initial_of_program {p : CsyntaxProgram} {s : CState}
    (hgood : ProgramGood2 p) (hnv : VerifierWFProofs.ProgramNonvolatile p)
    (hinit : InitialState p s) : StateInvariant2 (globalenvC p) s :=
  ⟨stateGood2_initial hgood hinit, RuntimeNonvolatile.initialState_nonvolatile hnv hinit⟩

theorem stateInvariant2_step_of_program {S : ExtSpec} {p : CsyntaxProgram}
    {source target : CState} {trace : Trace}
    (hgood : ProgramGood2 p) (hnv : VerifierWFProofs.ProgramNonvolatile p)
    (hstep : CompCert.Step S (globalenvC p) source trace target)
    (hsource : StateInvariant2 (globalenvC p) source)
    (hnonstuck : target ≠ .Stuckstate) : StateInvariant2 (globalenvC p) target :=
  ⟨stateGood2_step_nonstuck (internalFunctionsGood2_of_programGood2 hgood)
      hstep hsource.ordering hnonstuck,
    RuntimeNonvolatile.step_preserves_nonstuck hnv hstep hsource.nonvolatile hnonstuck⟩

/-! ## For verifier-accepted programs -/

/-- Identifier positivity (`VerifierWF.ProgramIdentsPos`, checked by
`VerifierWF.checkIdentifiers`) makes every statically bound name non-zero. -/
theorem programBoundSPos_of_identsPos {p : CsyntaxProgram}
    (h : VerifierWF.ProgramIdentsPos p) : EnvBindingR2.ProgramBoundSPos p := by
  intro id f hmem x ty hb
  rcases hb with hl | ⟨_, hg⟩
  · exact h.2 id f hmem x (List.mem_map_of_mem (f := Prod.fst) hl)
  · exact h.1 x hg

/-- The checker establishes the program-level R2 obligation: the R2 check
(`VerifierWF.Wf.noUnseqR2`, from `checkUnorderedProgram`) plus identifier
positivity (`VerifierWF.Wf.identsPos`). -/
theorem wf_programGood2 {firstUnused : Ident} {p : CsyntaxProgram}
    (hwf : VerifierWF.Wf firstUnused p) : ProgramGood2 p :=
  programGood2_of_programNoUnseqR2 hwf.noUnseqR2
    (programBoundSPos_of_identsPos hwf.identsPos)

/-- Every initial state of a verifier-accepted program satisfies the combined
R2 invariant. -/
theorem stateInvariant2_initial {firstUnused : Ident} {p : CsyntaxProgram} {s : CState}
    (hwf : VerifierWF.Wf firstUnused p) (hinit : InitialState p s) :
    StateInvariant2 (globalenvC p) s :=
  stateInvariant2_initial_of_program (wf_programGood2 hwf)
    (VerifierWFProofs.wf_nonvolatile hwf) hinit

/-- A non-stuck Csem transition preserves the combined R2 invariant. -/
theorem stateInvariant2_step {firstUnused : Ident} {S : ExtSpec} {p : CsyntaxProgram}
    {source target : CState} {trace : Trace}
    (hwf : VerifierWF.Wf firstUnused p)
    (hstep : CompCert.Step S (globalenvC p) source trace target)
    (hsource : StateInvariant2 (globalenvC p) source)
    (hnonstuck : target ≠ .Stuckstate) : StateInvariant2 (globalenvC p) target :=
  stateInvariant2_step_of_program (wf_programGood2 hwf)
    (VerifierWFProofs.wf_nonvolatile hwf) hstep hsource hnonstuck

/-- Every non-stuck Csem-reachable state of a verifier-accepted program
satisfies the combined R2 invariant. -/
theorem reachable_nonstuck_invariant2 {firstUnused : Ident} {S : ExtSpec}
    {p : CsyntaxProgram} {s : CState}
    (hwf : VerifierWF.Wf firstUnused p)
    (hreachable : Safety.Reachable (Csem.semantics S p) s)
    (hnonstuck : s ≠ .Stuckstate) : StateInvariant2 (globalenvC p) s :=
  ⟨reachable_nonstuck_good2 (wf_programGood2 hwf) hreachable hnonstuck,
    RuntimeNonvolatile.reachable_nonstuck_nonvolatile hwf hreachable hnonstuck⟩

/-! ## Practical corollary -/

/-- An effect-free redex selected in an invariant state is silent and keeps
the memory (only the non-volatility half is used). -/
theorem selected_effectFree_rred_silent_memory2
    {S : ExtSpec} {ge ge' : CGenv} {function : Function}
    {context : Expr → Expr} {redex after : Expr} {k : Cont}
    {environment : CEnv} {memory memory' : Mem} {trace : Trace}
    (hinvariant : StateInvariant2 ge'
      (.ExprState function (context redex) k environment memory))
    (hcontext : Context .RV .RV context)
    (heffectFree : VerifierWF.EffectFree redex)
    (hred : Rred S ge redex memory trace after memory') :
    trace = E0 ∧ memory' = memory :=
  PureCsem.effectFree_rred_silent_memory heffectFree
    (NonvolatileCsem.context_hole_typeIsVolatile_false
      hcontext hinvariant.nonvolatile.2.1)
    hred

end RuntimeInvariantR2
end SafeCompCert
