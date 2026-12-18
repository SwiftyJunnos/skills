/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemStrategyShapeR2
import SafeCompCert.CsemConfluenceR2

/-!
# Csem safety from Cstrategy safety under the R2 discipline (U7)

R2 counterpart of the former `CsemStrategyReflect` (deleted with the
old discipline).  It instantiates the reflection
package `ConfluentReflectionR2Spike.Hyps2` (which has no mixed diamond) for
Csem and Cstrategy:

* invariant: `CsemConfluenceR2.Inv2` (`Stuckstate` or
  `RuntimeInvariantR2.StateInvariant2`);
* `p_conf`, `mixed_strip`, `postpone`: `CsemConfluenceR2` (U7a), through
  `Hyps2.ofDebt`;
* `t_shape`: `CsemStrategyShapeR2.t_shape2_of_program` (U7b).

The package is built from the program-level R2 hypotheses
(`RuntimeWFR2.ProgramGood2`, `VerifierWFProofs.ProgramNonvolatile`), which is
what an R2 checker will provide (`hyps2_of_program`,
`cstrategySafe_implies_csemSafe_of_program`).

**Instance for the checker.**  `VerifierWF.Wf` implies both program-level
hypotheses (`RuntimeInvariantR2.wf_programGood2`, from the R2 check
`checkUnorderedProgram` and identifier positivity, and
`VerifierWFProofs.wf_nonvolatile`).  The `Wf` corollaries
`cstrategySafe_implies_csemSafe_R2` and `csemSafe_iff_strategySafe_R2` are
the Csem/Cstrategy safety equivalence used by the final theorem
(`SafeCsharpminorFinal`, stage A).

At state level, `no_bad_R2` gives no-stuck-reachability from any
`StateInvariant2` state that is Cstrategy-safe.
-/

namespace SafeCompCert
namespace CsemStrategyReflectR2

open CompCert
open CompCert.Smallstep
open WfCsemStrategy
open CsemPureStep
open ConfluentReflection
open ConfluentReflectionR2Spike
open CsemConfluenceR2

variable {S : ExtSpec} {p : CsyntaxProgram}

/-! ## Program-level instance -/

/-- `Inv2` is preserved by Csem steps, from the program-level R2 hypotheses. -/
theorem inv2_step_of_program (hgood : RuntimeWFR2.ProgramGood2 p)
    (hnv : VerifierWFProofs.ProgramNonvolatile p) {s s' : CState} {t : Trace}
    (hs : Inv2 p s) (hstep : CompCert.Step S (globalenvC p) s t s') : Inv2 p s' := by
  rcases hs with rfl | hs
  · exact (CsemConfluence.stuckstate_nostep hstep).elim
  · by_cases h : s' = .Stuckstate
    · exact Or.inl h
    · exact Or.inr (RuntimeInvariantR2.stateInvariant2_step_of_program hgood hnv hstep hs h)

/-- `Inv2` meets the abstract U7a interface, from the program-level R2
hypotheses. -/
theorem focusInv_of_program (hgood : RuntimeWFR2.ProgramGood2 p)
    (hnv : VerifierWFProofs.ProgramNonvolatile p) : FocusInv S p (Inv2 p) where
  focus := by
    intro f a k e m hs
    rcases hs with h | hs
    · cases h
    · exact ⟨hs.ordering.2.1, hs.nonvolatile.2.1⟩
  step := fun hs hstep => inv2_step_of_program hgood hnv hs hstep

/-- The `t_shape` obligation, on `Inv2`. -/
theorem t_shape_inv2 (hgood : RuntimeWFR2.ProgramGood2 p)
    (hnv : VerifierWFProofs.ProgramNonvolatile p) {q q' : CState} {t : Trace}
    (hq : Inv2 p q) (h : (Cstrategy.semantics S p).step q t q') :
    CsemStrategyShape.Shape S (globalenvC p) q t q' := by
  rcases hq with rfl | hq
  · rcases h with h | h <;> cases h
  · exact CsemStrategyShapeR2.t_shape2_of_program hgood hnv hq h

/-- **R2 reflection hypotheses** for Csem and Cstrategy, from the
program-level R2 discipline.  The mixed diamond is not needed. -/
def hyps2_of_program (hgood : RuntimeWFR2.ProgramGood2 p)
    (hnv : VerifierWFProofs.ProgramNonvolatile p) :
    Hyps2 (Csem.semantics S p) (Cstrategy.semantics S p).step
      (Cstrategy.semantics S p).initialState (Cstrategy.semantics S p).finalState :=
  Hyps2.ofDebt (Inv2 p) (PStep S (globalenvC p)) rank
    (debtHyps (focusInv_of_program hgood hnv))
    (fun _ h => Or.inr (RuntimeInvariantR2.stateInvariant2_initial_of_program hgood hnv h))
    (fun _ _ _ hs hstep => inv2_step_of_program hgood hnv hs hstep)
    (fun _ h => h)
    (fun _ _ _ h => h)
    (fun _ _ _ h => by
      cases h
      intro t s' hstep
      rcases hstep with h | h <;> cases h)
    (fun _ _ _ h => pstep_step h)
    (fun _ _ _ h => pstep_rank h)
    (p_conf (focusInv_of_program hgood hnv))
    (fun _ _ _ hq h => t_shape_inv2 hgood hnv hq h)

/-- **Cstrategy safety implies Csem safety** under the program-level R2
discipline. -/
theorem cstrategySafe_implies_csemSafe_of_program
    (hgood : RuntimeWFR2.ProgramGood2 p) (hnv : VerifierWFProofs.ProgramNonvolatile p) :
    CstrategySafe S p → Safety.CsemSafe S p :=
  fun h => (hyps2_of_program hgood hnv).safe_reflect h

/-- Safety equivalence of Csem and Cstrategy under the program-level R2
discipline. -/
theorem csemSafe_iff_strategySafe_of_program
    (hgood : RuntimeWFR2.ProgramGood2 p) (hnv : VerifierWFProofs.ProgramNonvolatile p) :
    Safety.CsemSafe S p ↔ CstrategySafe S p :=
  ⟨csemSafe_implies_cstrategySafe S p, cstrategySafe_implies_csemSafe_of_program hgood hnv⟩

/-! ## Instance for the checker (`VerifierWF.Wf`) -/

/-- R2 reflection hypotheses for programs accepted by `VerifierWF`. -/
def hyps2 {firstUnused : Ident} (hwf : VerifierWF.Wf firstUnused p) :
    Hyps2 (Csem.semantics S p) (Cstrategy.semantics S p).step
      (Cstrategy.semantics S p).initialState (Cstrategy.semantics S p).finalState :=
  hyps2_of_program (RuntimeInvariantR2.wf_programGood2 hwf) (VerifierWFProofs.wf_nonvolatile hwf)

/-- **Cstrategy safety implies Csem safety**, through the R2 chain, for
programs accepted by `VerifierWF`. -/
theorem cstrategySafe_implies_csemSafe_R2 {firstUnused : Ident}
    (hwf : VerifierWF.Wf firstUnused p) :
    CstrategySafe S p → Safety.CsemSafe S p :=
  fun h => (hyps2 hwf).safe_reflect h

/-- Alias with the name used in the R2 plan. -/
theorem csemSafe_of_cstrategySafe_R2 {firstUnused : Ident}
    (hwf : VerifierWF.Wf firstUnused p) (h : CstrategySafe S p) : Safety.CsemSafe S p :=
  cstrategySafe_implies_csemSafe_R2 hwf h

/-- **Safety equivalence** of Csem and Cstrategy, through the R2 chain, for
programs accepted by `VerifierWF`. -/
theorem csemSafe_iff_strategySafe_R2 {firstUnused : Ident}
    (hwf : VerifierWF.Wf firstUnused p) :
    Safety.CsemSafe S p ↔ CstrategySafe S p :=
  ⟨csemSafe_implies_cstrategySafe S p, cstrategySafe_implies_csemSafe_R2 hwf⟩

/-! ## State-level statements -/

/-- From any `StateInvariant2` state from which Cstrategy cannot get stuck,
Csem cannot reach a stuck state. -/
theorem no_bad_R2_of_program
    (hgood : RuntimeWFR2.ProgramGood2 p) (hnv : VerifierWFProofs.ProgramNonvolatile p)
    {s : CState} (hinv : RuntimeInvariantR2.StateInvariant2 (globalenvC p) s)
    (htok : TOK (Csem.semantics S p) (Cstrategy.semantics S p).step
      (Cstrategy.semantics S p).initialState (Cstrategy.semantics S p).finalState s) :
    ∀ n, ¬ BadN (Csem.semantics S p) n s :=
  fun n hbad => (hyps2_of_program hgood hnv).no_bad n s htok (Or.inr hinv) n (Nat.le_refl n) hbad

/-- `no_bad_R2_of_program` for programs accepted by `VerifierWF`. -/
theorem no_bad_R2 {firstUnused : Ident} (hwf : VerifierWF.Wf firstUnused p)
    {s : CState} (hinv : RuntimeInvariantR2.StateInvariant2 (globalenvC p) s)
    (htok : TOK (Csem.semantics S p) (Cstrategy.semantics S p).step
      (Cstrategy.semantics S p).initialState (Cstrategy.semantics S p).finalState s) :
    ∀ n, ¬ BadN (Csem.semantics S p) n s :=
  no_bad_R2_of_program (RuntimeInvariantR2.wf_programGood2 hwf)
    (VerifierWFProofs.wf_nonvolatile hwf) hinv htok

end CsemStrategyReflectR2
end SafeCompCert
