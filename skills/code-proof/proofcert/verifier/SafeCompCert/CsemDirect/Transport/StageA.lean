/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemCallTransferR2
import SafeCompCert.CsemDirect.Bigstep.ContIndep

/-!
# Stage A at call level: Cstrategy progress up to a `Kstop` return gives Csem progress

The program-level stage A (`CsemStrategyReflectR2.cstrategySafe_implies_csemSafe_R2`) speaks
about whole programs, whose final states are the returns of an `int` to `Kstop`.  A function
call returns any value, so its safety cannot be stated with the whole-program final states.
This module instantiates the same R2 reflection package (`ConfluentReflectionR2Spike.Hyps2`)
for the per-call semantics `csemK S ge`: Csem steps, **every** return to `Kstop` final
(`InertDebt.csemWith S ge (fun _ => False) (fun s _ => RetAtStop s)`), no initial state (the
statement is about one state).  All the pieces are the existing ones:

* the debt interface (`DebtHyps`): `InertDebt.ahead_transport_gen` / `behind_transport_gen`
  (they hold for any final-state predicate invariant under the inert congruence; `RetAtStop` is,
  `kret_stateRel`), `CsemConfluenceR2.pend_start`, `pend_step`, `pend_nostuck_gen`, `mixed`;
* `p_conf` (`CsemConfluenceR2.p_conf`, transported from the whole-program `Join` because the
  targets of pure steps are never returns, `join_csemK`);
* `t_shape` (`CsemStrategyReflectR2.t_shape_inv2`).

Main result, `csem_progress_of_strategy`: from a state satisfying the R2 runtime invariant
(`RuntimeInvariantR2.StateInvariant2`), if every Cstrategy run reaches only returns to `Kstop`
or states with a Cstrategy step, then every Csem run reaches only returns to `Kstop` or states
with a Csem step.  `csem_progress_of_strategy_call` specialises it to the call states
`Callstate fd args Kstop m` of the functions of a `VerifierWF`-accepted program, for which the
invariant holds for all arguments and memories.  No hypothesis on the external functions `S`.
-/

namespace SafeCompCert
namespace CsemDirect
namespace Transport

open CompCert
open CompCert.Smallstep
open CsemPureStep
open CsemConfluence
open CsemConfluenceR2
open ConfluentReflection (BadN Join TOK)
open ConfluentReflectionR2Spike (DebtHyps Hyps2)
open Bigstep (RetAtStop retAtStop_no_step retAtStop_no_stepT)

/-- The per-call Csem semantics: Csem steps, every return to `Kstop` is final, no initial
state. -/
abbrev csemK (S : ExtSpec) (ge : CGenv) : Semantics :=
  InertDebt.csemWith S ge (fun _ => False) (fun s _ => RetAtStop s)

/-- Returns to `Kstop` are invariant under the inert congruence (whose continuation relation
relates `Kstop` only to itself). -/
theorem kret_stateRel {Rx R : CEnv → Nat → Expr → Expr → Prop} {j : Nat} {x y : CState}
    (h : InertDebt.StateRel Rx R j x y) : RetAtStop x ↔ RetAtStop y := by
  constructor
  · rintro ⟨v, m, rfl⟩
    cases h with
    | ret hk => cases hk; exact ⟨_, _, rfl⟩
  · rintro ⟨v, m, rfl⟩
    cases h with
    | ret hk => cases hk; exact ⟨_, _, rfl⟩

variable {S : ExtSpec} {p : CsyntaxProgram}

/-- The debt interface for the per-call semantics. -/
def debtK {Inv : CState → Prop} (hI : FocusInv S p Inv) :
    DebtHyps (csemK S (globalenvC p)) Inv (PStep S (globalenvC p)) where
  Ahead := InertDebt.Ahead (globalenvC p)
  ahead_transport j b a n h hb :=
    InertDebt.ahead_transport_gen (F := fun s _ => RetAtStop s) (fun h => kret_stateRel h) n j b a h hb
  behind_transport j b a n h hb :=
    InertDebt.behind_transport_gen (F := fun s _ => RetAtStop s) (fun h => kret_stateRel h) n j b a h hb
  Pend := Pend S p Inv
  pend_start := pend_start hI
  pend_step := pend_step hI
  pend_nostuck := pend_nostuck_gen
  mixed := mixed hI

/-- A stuck state of Csem that is not a return to `Kstop` is stuck in `csemK`. -/
theorem stuck_csemK {s : CState} (h : Safety.Stuck (Csem.semantics S p) s) (hk : ¬ RetAtStop s) :
    Safety.Stuck (csemK S (globalenvC p)) s :=
  ⟨h.1, fun _ hf => hk hf⟩

/-- `p_conf` for the per-call semantics: the targets of pure steps are never returns. -/
theorem join_csemK {s₁ s₂ : CState}
    (h : Join (Csem.semantics S p) (PStep S (globalenvC p)) s₁ s₂) :
    Join (csemK S (globalenvC p)) (PStep S (globalenvC p)) s₁ s₂ := by
  rcases h with h | ⟨hs, hp⟩ | ⟨hs, hp⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨stuck_csemK hs (CsemRunsR2.pstep_not_kstopRet hp), hp⟩)
  · exact Or.inr (Or.inr ⟨stuck_csemK hs (CsemRunsR2.pstep_not_kstopRet hp), hp⟩)

/-- **The R2 reflection package for the per-call semantics** (strategy: Cstrategy, final
states: returns to `Kstop`), from the program-level R2 hypotheses. -/
def hyps2K (hgood : RuntimeWFR2.ProgramGood2 p) (hnv : VerifierWFProofs.ProgramNonvolatile p) :
    Hyps2 (csemK S (globalenvC p)) (Cstrategy.Step S (globalenvC p)) (fun _ => False)
      (fun s _ => RetAtStop s) :=
  ConfluentReflectionR2Spike.Hyps2.ofDebt (Inv2 p) (PStep S (globalenvC p)) rank
    (debtK (CsemStrategyReflectR2.focusInv_of_program hgood hnv))
    (fun _ h => h.elim)
    (fun _ _ _ hs hstep => CsemStrategyReflectR2.inv2_step_of_program hgood hnv hs hstep)
    (fun _ h => h)
    (fun _ _ _ h => h)
    (fun _ _ _ h _ _ hstep => retAtStop_no_step h hstep)
    (fun _ _ _ h => pstep_step h)
    (fun _ _ _ h => pstep_rank h)
    (fun s s₁ s₂ hs h1 h2 =>
      (p_conf (CsemStrategyReflectR2.focusInv_of_program hgood hnv) s s₁ s₂ hs h1 h2).imp id
        join_csemK)
    (fun _ _ _ hq h => CsemStrategyReflectR2.t_shape_inv2 hgood hnv hq h)

/-- **Stage A, state level, per call.**  From a state satisfying the R2 runtime invariant, if
no Cstrategy run gets stuck before a return to `Kstop` (every reached state is such a return or
has a Cstrategy step), then no Csem run does (for every evaluation order). -/
theorem csem_progress_of_strategy_of_program (hgood : RuntimeWFR2.ProgramGood2 p)
    (hnv : VerifierWFProofs.ProgramNonvolatile p) {q : CState}
    (hq : RuntimeInvariantR2.StateInvariant2 (globalenvC p) q)
    (hT : ∀ t q', Star (Cstrategy.Step S (globalenvC p)) q t q' →
      RetAtStop q' ∨ ∃ t' q'', Cstrategy.Step S (globalenvC p) q' t' q'') :
    ∀ t q', Star (CompCert.Step S (globalenvC p)) q t q' →
      RetAtStop q' ∨ ∃ t' q'', CompCert.Step S (globalenvC p) q' t' q'' := by
  intro t q' hstar
  by_cases hk : RetAtStop q'
  · exact Or.inl hk
  by_cases hs : ∃ t' q'', CompCert.Step S (globalenvC p) q' t' q''
  · exact Or.inr hs
  exfalso
  obtain ⟨n, hn⟩ := StarN.exists_of_star hstar
  have htok : TOK (csemK S (globalenvC p)) (Cstrategy.Step S (globalenvC p)) (fun _ => False)
      (fun s _ => RetAtStop s) q := by
    intro t₁ q₁ h₁
    rcases hT t₁ q₁ h₁ with hk₁ | hs₁
    · exact Or.inl ⟨0, hk₁⟩
    · exact Or.inr hs₁
  exact (hyps2K (S := S) hgood hnv).no_bad n q htok (Or.inr hq) n (Nat.le_refl n)
    ⟨t, q', hn, fun t' q'' h => hs ⟨t', q'', h⟩, fun _ h => hk h⟩

/-- `csem_progress_of_strategy_of_program` for programs accepted by `VerifierWF`. -/
theorem csem_progress_of_strategy {firstUnused : Ident} (hwf : VerifierWF.Wf firstUnused p)
    {q : CState} (hq : RuntimeInvariantR2.StateInvariant2 (globalenvC p) q)
    (hT : ∀ t q', Star (Cstrategy.Step S (globalenvC p)) q t q' →
      RetAtStop q' ∨ ∃ t' q'', Cstrategy.Step S (globalenvC p) q' t' q'') :
    ∀ t q', Star (CompCert.Step S (globalenvC p)) q t q' →
      RetAtStop q' ∨ ∃ t' q'', CompCert.Step S (globalenvC p) q' t' q'' :=
  csem_progress_of_strategy_of_program (RuntimeInvariantR2.wf_programGood2 hwf)
    (VerifierWFProofs.wf_nonvolatile hwf) hq hT

/-- The R2 runtime invariant holds at every call from `Kstop` of a function of an accepted
program, for all arguments and memories. -/
theorem stateInvariant2_callstate_kstop {firstUnused : Ident} (hwf : VerifierWF.Wf firstUnused p)
    {b : Block} {fd : CFundefC} (hfind : Genv.findFunctPtr (globalenvC p).genvGenv b = some fd)
    (args : List Val) (m : Mem) :
    RuntimeInvariantR2.StateInvariant2 (globalenvC p) (.Callstate fd args .Kstop m) := by
  rcases CsemCallTransferR2.inv2_callstate_kstop (RuntimeInvariantR2.wf_programGood2 hwf)
    (VerifierWFProofs.wf_nonvolatile hwf) hfind args m with h | h
  · cases h
  · exact h

/-- **Stage A for one call of a function of an accepted program**: Cstrategy progress up to the
return gives Csem progress up to the return, for every evaluation order. -/
theorem csem_progress_of_strategy_call {firstUnused : Ident} (hwf : VerifierWF.Wf firstUnused p)
    {b : Block} {fd : CFundefC} (hfind : Genv.findFunctPtr (globalenvC p).genvGenv b = some fd)
    {args : List Val} {m : Mem}
    (hT : ∀ t q', Star (Cstrategy.Step S (globalenvC p)) (.Callstate fd args .Kstop m) t q' →
      RetAtStop q' ∨ ∃ t' q'', Cstrategy.Step S (globalenvC p) q' t' q'') :
    ∀ t q', Star (CompCert.Step S (globalenvC p)) (.Callstate fd args .Kstop m) t q' →
      RetAtStop q' ∨ ∃ t' q'', CompCert.Step S (globalenvC p) q' t' q'' :=
  csem_progress_of_strategy hwf (stateInvariant2_callstate_kstop hwf hfind args m) hT

end Transport
end CsemDirect
end SafeCompCert
