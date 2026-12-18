/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.Foundation
import CompCert.Common.Smallstep
import CompCert.Cfrontend.Semantics

/-!
# Whole-program safety

This module fixes the notion of safety used by the verifier.  In contrast to
CompCert's local `Semantics.Safe`, whole-program safety ranges over every
observable trace: every initial state must satisfy `Semantics.SafeAlong`.

The definitions are language-independent.  In particular, an assertion
failure is characterized by its semantic behaviour (it is neither final nor
able to step), rather than by depending on the concrete `SafeClight` state
type.  The `SafeClight` semantics can therefore instantiate
`AssertFailureSpec` for its `AssertFail` constructor without creating an
import cycle.
-/

namespace SafeCompCert
namespace Safety

open CompCert
open CompCert.Smallstep

universe u

/-- A state is immediately able to make progress when it is either a final
state or has at least one outgoing transition. -/
def Progress (L : Semantics.{u}) (state : L.State) : Prop :=
  (∃ result, L.finalState state result) ∨
    (∃ trace next, L.step state trace next)

/-- A genuinely stuck state: it is not final and cannot take a transition. -/
def Stuck (L : Semantics.{u}) (state : L.State) : Prop :=
  L.Nostep state ∧ ∀ result, ¬ L.finalState state result

/-- Reachability from a particular state, along an arbitrary observable
trace. -/
def Reaches (L : Semantics.{u}) (source target : L.State) : Prop :=
  ∃ trace, Star L.step source trace target

/-- Reachability from some program initial state, along an arbitrary
observable trace. -/
def Reachable (L : Semantics.{u}) (state : L.State) : Prop :=
  ∃ initial trace,
    L.initialState initial ∧ Star L.step initial trace state

/-- Whole-program safety.  All initial states are safe along all traces, not
only along silent prefixes. -/
def ProgramSafe (L : Semantics.{u}) : Prop :=
  ∀ initial, L.initialState initial → L.SafeAlong initial

/-- Source-level spelling used by the public verifier theorem.  Like
`ProgramSafe`, it holds vacuously for a program without initial state; pair it
with `∃ s, (Csem.semantics S program).initialState s` for non-vacuity (for a
program accepted by `VerifierWF`: `VerifierWF.Wf.hasInitialState`). -/
def CsemSafe (S : ExtSpec) (program : SourceProgram) : Prop :=
  ProgramSafe (Csem.semantics S program)

theorem progress_iff_not_stuck (L : Semantics.{u}) (state : L.State) :
    Progress L state ↔ ¬ Stuck L state := by
  classical
  constructor
  · intro hprogress hstuck
    rcases hstuck with ⟨hnostep, hnotfinal⟩
    rcases hprogress with ⟨result, hfinal⟩ | ⟨trace, next, hstep⟩
    · exact hnotfinal result hfinal
    · exact hnostep trace next hstep
  · intro hnot
    by_cases hfinal : ∃ result, L.finalState state result
    · exact .inl hfinal
    · by_cases hstep : ∃ trace next, L.step state trace next
      · exact .inr hstep
      · exfalso
        apply hnot
        refine ⟨?_, ?_⟩
        · intro trace next step
          exact hstep ⟨trace, next, step⟩
        · intro result final
          exact hfinal ⟨result, final⟩

/-- `SafeAlong` is equivalently progress at every state reachable along an
arbitrary trace.  The inner silent closure in `Semantics.Safe` is absorbed by
concatenating traces. -/
theorem safeAlong_iff_reachable_progress (L : Semantics.{u})
    (source : L.State) :
    L.SafeAlong source ↔
      ∀ trace state, Star L.step source trace state → Progress L state := by
  constructor
  · intro hsafe trace state hstar
    exact hsafe trace state hstar state (Star.refl state)
  · intro hprogress trace state hstar
    intro final hsilent
    exact hprogress (trace ++ []) final (by simpa using hstar.trans hsilent)

/-- A flattened characterization of whole-program safety, convenient for
per-pass preservation and reflection proofs. -/
theorem programSafe_iff_reachable_progress (L : Semantics.{u}) :
    ProgramSafe L ↔ ∀ state, Reachable L state → Progress L state := by
  constructor
  · intro hsafe state hreachable
    rcases hreachable with ⟨initial, trace, hinitial, hstar⟩
    exact (safeAlong_iff_reachable_progress L initial).mp
      (hsafe initial hinitial) trace state hstar
  · intro hprogress initial hinitial
    apply (safeAlong_iff_reachable_progress L initial).mpr
    intro trace state hstar
    exact hprogress state ⟨initial, trace, hinitial, hstar⟩

theorem safeAlong_iff_no_reachable_stuck (L : Semantics.{u})
    (source : L.State) :
    L.SafeAlong source ↔
      ∀ state, Reaches L source state → ¬ Stuck L state := by
  rw [safeAlong_iff_reachable_progress]
  constructor
  · intro hprogress state hreach
    rcases hreach with ⟨trace, hstar⟩
    exact (progress_iff_not_stuck L state).mp (hprogress trace state hstar)
  · intro hnostuck trace state hstar
    exact (progress_iff_not_stuck L state).mpr
      (hnostuck state ⟨trace, hstar⟩)

theorem programSafe_iff_no_reachable_stuck (L : Semantics.{u}) :
    ProgramSafe L ↔ ∀ state, Reachable L state → ¬ Stuck L state := by
  rw [programSafe_iff_reachable_progress]
  constructor
  · intro hprogress state hreachable
    exact (progress_iff_not_stuck L state).mp (hprogress state hreachable)
  · intro hnostuck state hreachable
    exact (progress_iff_not_stuck L state).mpr (hnostuck state hreachable)

/-- Semantic obligations for states representing failed assertions.  A
language-specific semantics supplies `isAssertFailure`; this record states
that every such state is non-final and has no outgoing transition. -/
structure AssertFailureSpec (L : Semantics.{u})
    (isAssertFailure : L.State → Prop) : Prop where
  nostep : ∀ {state}, isAssertFailure state → L.Nostep state
  notFinal : ∀ {state}, isAssertFailure state →
    ∀ result, ¬ L.finalState state result

namespace AssertFailureSpec

theorem stuck {L : Semantics.{u}} {isAssertFailure : L.State → Prop}
    (spec : AssertFailureSpec L isAssertFailure) {state : L.State}
    (hfail : isAssertFailure state) : Stuck L state :=
  ⟨spec.nostep hfail, spec.notFinal hfail⟩

theorem notSafe {L : Semantics.{u}} {isAssertFailure : L.State → Prop}
    (spec : AssertFailureSpec L isAssertFailure) {state : L.State}
    (hfail : isAssertFailure state) : ¬ L.Safe state := by
  intro hsafe
  rcases hsafe state (Star.refl state) with hfinal | hstep
  · rcases hfinal with ⟨result, hfinal⟩
    exact spec.notFinal hfail result hfinal
  · rcases hstep with ⟨trace, next, hstep⟩
    exact spec.nostep hfail trace next hstep

theorem notSafeAlongOfReachable
    {L : Semantics.{u}} {isAssertFailure : L.State → Prop}
    (spec : AssertFailureSpec L isAssertFailure)
    {source failed : L.State} (hreach : Reaches L source failed)
    (hfail : isAssertFailure failed) : ¬ L.SafeAlong source := by
  intro hsafe
  rcases hreach with ⟨trace, hstar⟩
  exact spec.notSafe hfail (hsafe trace failed hstar)

/-- Reaching an assertion failure from a program initial state refutes
whole-program safety. -/
theorem notProgramSafeOfReachable
    {L : Semantics.{u}} {isAssertFailure : L.State → Prop}
    (spec : AssertFailureSpec L isAssertFailure)
    {failed : L.State} (hreachable : Reachable L failed)
    (hfail : isAssertFailure failed) : ¬ ProgramSafe L := by
  intro hsafe
  rcases hreachable with ⟨initial, trace, hinitial, hstar⟩
  exact spec.notSafeAlongOfReachable ⟨trace, hstar⟩ hfail
    (hsafe initial hinitial)

end AssertFailureSpec

namespace ProgramSafe

/-- A safe program cannot reach a stuck state from any initial state. -/
theorem noStuck {L : Semantics.{u}} (hsafe : ProgramSafe L)
    {state : L.State} (hreachable : Reachable L state) : ¬ Stuck L state :=
  (programSafe_iff_no_reachable_stuck L).mp hsafe state hreachable

/-- In particular, a safe program cannot reach an assertion failure. -/
theorem noAssertFailure
    {L : Semantics.{u}} {isAssertFailure : L.State → Prop}
    (hsafe : ProgramSafe L) (spec : AssertFailureSpec L isAssertFailure)
    {state : L.State} (hreachable : Reachable L state) :
    ¬ isAssertFailure state := by
  intro hfail
  exact hsafe.noStuck hreachable (spec.stuck hfail)

end ProgramSafe

end Safety

/-! Public aliases keep theorem statements compact while the definitions
remain grouped in `SafeCompCert.Safety`. -/

abbrev ProgramSafe := Safety.ProgramSafe
abbrev CsemSafe := Safety.CsemSafe

end SafeCompCert
