/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemRunsR2
import SafeCompCert.CstrategyProgressPure

/-!
# Function-spec transfer Csem → Cstrategy for `Kstop` calls (R2)

Discharges the strategy-progress obligation `CsemRunsR2.ProgressT` and
states the call-level transfer without it:

* `psafe_of_good`: a state from which Csem reaches a `Kstop` return is
  locally pure-safe (`CstrategyProgressPure.PSafe`).  This uses only the
  confluence half of the package (`strip`, `no_doom`), obtained by
  instantiating `ConfluentRuns.RHyps` with Csem itself as the "strategy"
  (`rhyps_self`), where progress and `t_shape` are trivial;
* `progressT_of_program`: strategy progress, from `psafe_of_good` and the
  pure-safety version of CompCert's progress (`CstrategyProgressPure.canEstep`);
* `runUntil_reflect_of_program` / `runUntil_reflect_wf`: every Csem run
  from an `Inv2` state up to the first return to `Kstop` is a Cstrategy run
  with the same trace and final state;
* `inv2_callstate_kstop` and `call_runUntil_reflect_wf`: the invariant holds
  at every call state `Callstate fd args Kstop m` with `fd` a function of the
  program, for **all** arguments and memories (it is purely syntactic), which
  gives the call-level statement with no reachability assumption.
-/

namespace SafeCompCert
namespace CsemCallTransferR2

open CompCert
open CompCert.Smallstep
open CsemPureStep
open CsemConfluence
open CsemConfluenceR2
open CsemRunsR2
open ConfluentRuns

variable {S : ExtSpec} {p : CsyntaxProgram}

/-- The confluence package with Csem as its own strategy: progress and
`t_shape` are trivial, so this only packages `p_conf` and the debt
interface, giving access to `strip` and `no_doom`. -/
def rhyps_self (hgood : RuntimeWFR2.ProgramGood2 p)
    (hnv : VerifierWFProofs.ProgramNonvolatile p) :
    RHyps (Step S (globalenvC p)) (Step S (globalenvC p)) KstopRet :=
  RHyps.ofDebt (Inv2 p) (PStep S (globalenvC p)) rank
    (debtRuns (CsemStrategyReflectR2.focusInv_of_program hgood hnv))
    (fun _ _ _ hs hstep => CsemStrategyReflectR2.inv2_step_of_program hgood hnv hs hstep)
    (fun _ _ _ hs => kstopRet_nostep hs)
    (fun _ _ h => pstep_not_kstopRet h)
    (fun _ _ _ h => pstep_step h)
    (fun _ _ _ hs hp h => pstep_trace (CsemStrategyReflectR2.focusInv_of_program hgood hnv)
      hs hp h)
    (fun _ _ _ h => pstep_rank h)
    (p_conf_runs (CsemStrategyReflectR2.focusInv_of_program hgood hnv))
    (fun _ _ _ _ _ hfin h => h.live.resolve_left hfin)
    (fun q _ q' _ h => ⟨q, q', .refl _, h, .refl _, fun _ u₁ h₁ _ => ⟨u₁, h₁, .refl _⟩⟩)

/-- **Terminating runs see no stuck redex.**  A state from which Csem
reaches a `Kstop` return is locally pure-safe. -/
theorem psafe_of_good (hgood : RuntimeWFR2.ProgramGood2 p)
    (hnv : VerifierWFProofs.ProgramNonvolatile p) {q f : CState} {n : Nat} {t : Trace}
    (hq : Inv2 p q) (h : GoodN (Step S (globalenvC p)) KstopRet n q t f) :
    CstrategyProgressPure.PSafe S (globalenvC p) q := by
  intro s' hps hstuck
  let H := rhyps_self (S := S) hgood hnv
  obtain ⟨m, -, hm⟩ := H.strip_star hq hps h
  exact H.no_doom m (H.pstar_inv hq hps) hstuck (fun _ _ h => stuckstate_nostep h) hm

/-- **Strategy progress before a `Kstop` return.** -/
theorem progressT_of_program (hgood : RuntimeWFR2.ProgramGood2 p)
    (hnv : VerifierWFProofs.ProgramNonvolatile p) : ProgressT S p := by
  intro q n t f hq hfin h
  cases n with
  | zero =>
      obtain ⟨rfl, -, hf⟩ := h.zero_inv
      exact (hfin hf).elim
  | succ n =>
      obtain ⟨q₁, t₁, t₂, hstep, h₁, -⟩ := h.succ_inv
      have hps := psafe_of_good hgood hnv hq h
      rcases hstep with hs | hs
      · cases hs with
        | step_lred C f a k e m a' m' hl hC =>
            obtain ⟨t', s', hs'⟩ := CstrategyProgressPure.canEstep hps
              (CstrategyProgressFinal.context_nonEval hC (CstrategyProgressFinal.lred_nonEval hl))
            exact ⟨t', s', Or.inl hs'⟩
        | step_rred C f a k e m t a' m' hr hC =>
            obtain ⟨t', s', hs'⟩ := CstrategyProgressPure.canEstep hps
              (CstrategyProgressFinal.context_nonEval hC (CstrategyProgressFinal.rred_nonEval hr))
            exact ⟨t', s', Or.inl hs'⟩
        | step_call C f a k e m fd vs ty hc hC =>
            obtain ⟨t', s', hs'⟩ := CstrategyProgressPure.canEstep hps
              (CstrategyProgressFinal.context_nonEval hC
                (CstrategyProgressFinal.callred_nonEval hc))
            exact ⟨t', s', Or.inl hs'⟩
        | step_stuck C f a k e m K hC hns =>
            exact ((rhyps_self (S := S) hgood hnv).good_not_dead_target
              (.stuck C f a k e m K hC hns) (fun _ _ h => stuckstate_nostep h) h₁).elim
      · exact ⟨t₁, q₁, Or.inr hs⟩

/-! ## The transfer theorems -/

/-- **Outcome transfer Csem → Cstrategy** from the program-level R2
hypotheses: a Csem run from an `Inv2` state up to the first return to
`Kstop` is a Cstrategy run with the same trace and the same final state. -/
theorem runUntil_reflect_of_program (hgood : RuntimeWFR2.ProgramGood2 p)
    (hnv : VerifierWFProofs.ProgramNonvolatile p) {q f : CState} {t : Trace}
    (hq : Inv2 p q) (h : CallRun.RunUntil (Step S (globalenvC p)) KstopRet q t f) :
    CallRun.RunUntil (Cstrategy.Step S (globalenvC p)) KstopRet q t f :=
  runUntil_reflect_of_progress hgood hnv (progressT_of_program hgood hnv) hq h

/-- `runUntil_reflect_of_program` for programs accepted by `VerifierWF`. -/
theorem runUntil_reflect_wf {firstUnused : Ident} (hwf : VerifierWF.Wf firstUnused p)
    {q f : CState} {t : Trace} (hq : Inv2 p q)
    (h : CallRun.RunUntil (Step S (globalenvC p)) KstopRet q t f) :
    CallRun.RunUntil (Cstrategy.Step S (globalenvC p)) KstopRet q t f :=
  runUntil_reflect_of_program (RuntimeInvariantR2.wf_programGood2 hwf)
    (VerifierWFProofs.wf_nonvolatile hwf) hq h

/-- The invariant holds at every call from `Kstop` of a function of the
program, for all arguments and memories. -/
theorem inv2_callstate_kstop (hgood : RuntimeWFR2.ProgramGood2 p)
    (hnv : VerifierWFProofs.ProgramNonvolatile p) {b : Block} {fd : CFundefC}
    (hfind : Genv.findFunctPtr (globalenvC p).genvGenv b = some fd)
    (args : List Val) (m : Mem) : Inv2 p (.Callstate fd args .Kstop m) := by
  -- Both components are syntactic facts about the function found at `b`; the `Kstop`
  -- continuation is trivially good and nonvolatile.
  refine Or.inr ⟨?_, ?_⟩
  · cases fd with
    | Internal f =>
        exact And.intro (RuntimeWFR2.functionEntryGood_of_findFunctPtr hgood hfind) (fun _ => trivial)
    | External ef targs tres cc => exact fun _ => trivial
  · cases fd with
    | Internal f =>
        exact And.intro (RuntimeNonvolatile.functionNonvolatile_of_findFunctPtr hnv hfind) trivial
    | External ef targs tres cc => exact trivial

/-- **Call-level transfer for verifier-accepted programs.**  For any function
`fd` of the program, any arguments and any memory: every Csem run of the call
`Callstate fd args Kstop m` up to its return is a Cstrategy run with the same
trace and the same final state (`Returnstate v Kstop m'`). -/
theorem call_runUntil_reflect_wf {firstUnused : Ident} (hwf : VerifierWF.Wf firstUnused p)
    {b : Block} {fd : CFundefC}
    (hfind : Genv.findFunctPtr (globalenvC p).genvGenv b = some fd)
    {args : List Val} {m : Mem} {t : Trace} {s₁ : CState}
    (h : CallRun.RunUntil (Step S (globalenvC p)) KstopRet (.Callstate fd args .Kstop m) t s₁) :
    CallRun.RunUntil (Cstrategy.Step S (globalenvC p)) KstopRet
      (.Callstate fd args .Kstop m) t s₁ :=
  runUntil_reflect_wf hwf (inv2_callstate_kstop (RuntimeInvariantR2.wf_programGood2 hwf)
    (VerifierWFProofs.wf_nonvolatile hwf) hfind args m) h

end CsemCallTransferR2
end SafeCompCert
