/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Smallstep.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Smallstep.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the GNU Lesser General Public License as        *)
(*  published by the Free Software Foundation, either version 2.1 of   *)
(*  the License, or  (at your option) any later version.               *)
(*  This file is also distributed under the terms of the               *)
(*  INRIA Non-Commercial License Agreement.                            *)
(*                                                                     *)
(* *********************************************************************)

MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file was translated from Coq into Lean 4
and modified (adapted to Lean 4, with definitions and proofs added or changed for the port) for
the CompCert port of the development repository of this package; changes made
from 2026-10-27 to 2026-10-27 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.Smallstep
import CompCert.Common.EventsDeterminacy

/-!
# Receptiveness, determinacy and the forward-to-backward theorem, up to `match_traces`

`Common/Smallstep.lean` states receptiveness and determinacy with exact trace
equality (`Smallstep.MatchTraces t₁ t₂ := t₁ = t₂`).  With exact traces,
determinacy of a semantics that performs an input (a volatile load from a
volatile block, an external call returning a value chosen by the
environment) is false.  The hypothesis of the former backward theorems,
`ExternalCallDeterminate S` (exact-trace determinacy of all external calls at
all symbol environments), is therefore unsatisfiable
(`externalCallDeterminate_false`).  The exact theory remains valid and is
used by the verifier with an environment-specific determinacy hypothesis
(`ExternalCallDeterminateOn`, for programs without volatile globals).

This module ports CompCert's own definitions (`Smallstep.v`, section
"Receptiveness and determinacy", and section `FORWARD_TO_BACKWARD`), in which
two transitions from the same state may emit different traces as long as
they match (`CompCert.MatchTraces ge`, CompCert's `match_traces`):

* `ReceptiveAt L ge` — CompCert's `receptive L` (`sr_receptive`, `sr_traces`);
* `DeterminateAt L ge` — CompCert's `determinate L` (`sd_determ`,
  `sd_traces`, `sd_initial_determ`, `sd_final_nostep`, `sd_final_determ`);
* `StronglyReceptiveAt L ge` — CompCert's `strongly_receptive L`;
* `Atomic.receptiveAt` — CompCert's `atomic_receptive`;
* `ForwardSimulation.toBackwardAt` — CompCert's
  `forward_to_backward_simulation` (proof of `f2b_simulation_step`);
* `ForwardSimulation.toBackwardStrongAt` — its composition with
  `factor_forward_simulation` and `atomic_receptive`, as used by
  `Compiler.v`.

CompCert's `semantics` record has a field `symbolenv`, the symbol
environment against which traces are matched, and its forward simulations
carry `fsim_public_preserved`.  The Lean `Semantics` has neither, so the
symbol environment is an explicit parameter (`ge`) and the public-symbol
preservation is an explicit hypothesis of `toBackwardAt` (`hpub`).
-/

namespace CompCert
namespace Smallstep

universe u v w

/-- CompCert's `receptive`: a transition can be replayed along any matching
trace; transitions emit at most one event. -/
structure ReceptiveAt (L : Semantics.{u}) (ge : Senv) : Prop where
  receptive : ∀ s t₁ s₁ t₂,
    L.step s t₁ s₁ → _root_.CompCert.MatchTraces ge t₁ t₂ → ∃ s₂, L.step s t₂ s₂
  singleEvents : L.SingleEvents

/-- CompCert's `determinate`: two transitions from the same state have
matching traces, and the same successor when their traces are equal. -/
structure DeterminateAt (L : Semantics.{u}) (ge : Senv) : Prop where
  determ : ∀ s t₁ s₁ t₂ s₂,
    L.step s t₁ s₁ → L.step s t₂ s₂ →
    _root_.CompCert.MatchTraces ge t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂)
  singleEvents : L.SingleEvents
  initialUnique : ∀ s₁ s₂,
    L.initialState s₁ → L.initialState s₂ → s₁ = s₂
  finalNostep : ∀ s r, L.finalState s r → L.Nostep s
  finalUnique : ∀ s r₁ r₂,
    L.finalState s r₁ → L.finalState s r₂ → r₁ = r₂

/-- CompCert's `strongly_receptive`: the first event of a transition can be
replaced by any matching event; traces are well behaved. -/
structure StronglyReceptiveAt (L : Semantics.{u}) (ge : Senv) : Prop where
  receptive : ∀ s ev₁ tail₁ s₁ ev₂,
    L.step s (ev₁ :: tail₁) s₁ →
    _root_.CompCert.MatchTraces ge [ev₁] [ev₂] →
    ∃ s₂ tail₂, L.step s (ev₂ :: tail₂) s₂
  wellBehaved : WellBehavedTraces L

namespace DeterminateAt

variable {L : Semantics.{u}} {ge : Senv}

/-- CompCert's `sd_determ_1`. -/
theorem stepMatch (D : DeterminateAt L ge) {s t₁ s₁ t₂ s₂}
    (h₁ : L.step s t₁ s₁) (h₂ : L.step s t₂ s₂) :
    _root_.CompCert.MatchTraces ge t₁ t₂ :=
  (D.determ s t₁ s₁ t₂ s₂ h₁ h₂).1

/-- CompCert's `sd_determ_2`. -/
theorem stepState (D : DeterminateAt L ge) {s t s₁ s₂}
    (h₁ : L.step s t s₁) (h₂ : L.step s t s₂) : s₁ = s₂ :=
  (D.determ s t s₁ t s₂ h₁ h₂).2 rfl

/-- CompCert's `sd_determ_3`. -/
theorem stepAgainstSilent (D : DeterminateAt L ge) {s t s₁ s₂}
    (h₁ : L.step s t s₁) (h₂ : L.step s [] s₂) : t = [] ∧ s₁ = s₂ := by
  have ht : t = [] := _root_.CompCert.MatchTraces.nil_right (D.stepMatch h₁ h₂)
  subst ht
  exact ⟨rfl, D.stepState h₁ h₂⟩

end DeterminateAt

namespace Atomic

/-- CompCert's `atomic_receptive`. -/
theorem receptiveAt (L : Semantics.{u}) {ge : Senv} (R : StronglyReceptiveAt L ge) :
    ReceptiveAt (atomic L) ge where
  receptive := by
    intro state t₁ state₁ t₂ hstep hm
    cases hstep with
    | silent hs =>
        rw [_root_.CompCert.MatchTraces.nil_left hm]
        exact ⟨_, .silent hs⟩
    | @start s ev tail s' hs =>
        have hlen := hm.length_eq
        cases t₂ with
        | nil => simp at hlen
        | cons ev₂ rest =>
            cases rest with
            | cons _ _ => simp at hlen
            | nil =>
                obtain ⟨s₂, tail₂, hs₂⟩ := R.receptive s ev tail s' ev₂ hs hm
                exact ⟨(tail₂, s₂), .start hs₂⟩
    | @emit ev tail s hout =>
        have hev : OutputEvent ev := hout ev (by simp)
        have ht₂ : t₂ = [ev] := by
          cases hm with
          | syscall => simp [OutputEvent] at hev
          | vload => simp [OutputEvent] at hev
          | vstore => rfl
          | annot => rfl
        subst ht₂
        exact ⟨_, .emit hout⟩
  singleEvents := singleEvents L

end Atomic

namespace ForwardSimulation

/-! ## CompCert's `FORWARD_TO_BACKWARD` section -/

section ForwardToBackward

variable {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}

/-- CompCert's `f2b_transitions`. -/
private inductive F2BTransition (S : ForwardSimulation L₁ L₂) :
    L₁.State → L₂.State → Prop where
  | final {s₁ s₂ s₁' r} :
      Star L₁.step s₁ [] s₁' → L₁.finalState s₁' r →
      L₂.finalState s₂ r → F2BTransition S s₁ s₂
  | step {s₁ s₂ s₁pre t s₁post s₂' i₁ i₂} :
      Star L₁.step s₁ [] s₁pre →
      L₁.step s₁pre t s₁post →
      Plus L₂.step s₂ t s₂' →
      S.matchState i₁ s₁pre s₂ →
      S.matchState i₂ s₁post s₂' →
      F2BTransition S s₁ s₂

/-- CompCert's `f2b_progress`. -/
private theorem f2bProgress (S : ForwardSimulation L₁ L₂) {i s₁ s₂}
    (hm : S.matchState i s₁ s₂) (hsafe : L₁.Safe s₁) :
    F2BTransition S s₁ s₂ := by
  induction i using S.order_wf.induction generalizing s₁ s₂ with
  | h i ih =>
      rcases hsafe s₁ (Star.refl s₁) with ⟨r, hf₁⟩ | ⟨t, s₁', hs₁⟩
      · exact .final (Star.refl _) hf₁ (S.match_final i s₁ s₂ r hm hf₁)
      · obtain ⟨i', s₂', hp | ⟨hz, hord⟩, hm'⟩ :=
          S.simulate i s₁ t s₁' s₂ hs₁ hm
        · exact .step (Star.refl _) hs₁ hp hm hm'
        · rcases Star.reflOrPlus hz with ⟨heq, ht⟩ | hp
          · subst s₂'
            subst t
            have hsafe' : L₁.Safe s₁' :=
              Semantics.safe_of_star (Star.one hs₁) hsafe
            cases ih i' hord hm' hsafe' with
            | final hpre hf₁' hf₂ =>
                exact .final (Star.left hs₁ hpre) hf₁' hf₂
            | step hpre hs hp hmPre hmPost =>
                exact .step (Star.left hs₁ hpre) hs hp hmPre hmPost
          · exact .step (Star.refl _) hs₁ hp hm hm'

/-- CompCert's `fsim_simulation_not_E0`. -/
private theorem simulationNotE0 (S : ForwardSimulation L₁ L₂) {s₁ t s₁'}
    (hs : L₁.step s₁ t s₁') (ht : t ≠ []) {i s₂} (hm : S.matchState i s₁ s₂) :
    ∃ i' s₂', Plus L₂.step s₂ t s₂' ∧ S.matchState i' s₁' s₂' := by
  obtain ⟨i', s₂', hp | ⟨hz, _⟩, hm'⟩ := S.simulate i s₁ t s₁' s₂ hs hm
  · exact ⟨i', s₂', hp, hm'⟩
  · rcases Star.reflOrPlus hz with ⟨_, ht'⟩ | hp
    · exact absurd ht' ht
    · exact ⟨i', s₂', hp, hm'⟩

/-- CompCert's `f2b_determinacy_inv`. -/
private theorem f2bDeterminacyInv {ge₁ ge₂ : Senv} (D : DeterminateAt L₂ ge₂)
    (hpub : ∀ id, ge₂.publicSymbol id = ge₁.publicSymbol id)
    {s₂ t' s₂' t'' s₂''}
    (h' : L₂.step s₂ t' s₂') (h'' : L₂.step s₂ t'' s₂'') :
    (t' = [] ∧ t'' = [] ∧ s₂' = s₂'') ∨
      (t' ≠ [] ∧ t'' ≠ [] ∧ _root_.CompCert.MatchTraces ge₁ t' t'') := by
  have hm := D.stepMatch h' h''
  by_cases ht' : t' = []
  · subst ht'
    have ht'' := _root_.CompCert.MatchTraces.nil_left hm
    subst ht''
    exact .inl ⟨rfl, rfl, D.stepState h' h''⟩
  · have ht'' : t'' ≠ [] := fun h => ht' ((hm.nil_iff).mpr h)
    exact .inr ⟨ht', ht'',
      _root_.CompCert.MatchTraces.preserved (fun id => (hpub id).symm) hm⟩

/-- CompCert's `f2b_determinacy_star`. -/
private theorem f2bDeterminacyStar {ge₂ : Senv} (D : DeterminateAt L₂ ge₂)
    {s s₁} (hsilent : Star L₂.step s [] s₁) :
    ∀ {t s₂ s₃}, L₂.step s₁ t s₂ → t ≠ [] → Star L₂.step s t s₃ →
      Star L₂.step s₁ t s₃ := by
  refine Star.e0_induction
    (fun s s₁ => ∀ {t s₂ s₃}, L₂.step s₁ t s₂ → t ≠ [] → Star L₂.step s t s₃ →
      Star L₂.step s₁ t s₃) ?_ ?_ hsilent
  · intro s t s₂ s₃ _ _ h
    exact h
  · intro sa sb sc hsilentStep ih t s₂ s₃ hstep ht hstar
    cases hstar with
    | refl => exact absurd rfl ht
    | @step _ sy _ ta tb hfirst htail =>
        obtain ⟨hta, hst⟩ := D.stepAgainstSilent hfirst hsilentStep
        subst hta
        subst hst
        exact ih hstep ht (by simpa using htail)

/-- CompCert's `f2b_index`. -/
private inductive F2BIndex where
  | before (n : Nat)
  | after (n : Nat)

/-- CompCert's `f2b_order`. -/
private inductive F2BOrder : F2BIndex → F2BIndex → Prop where
  | before {n' n} : n' < n → F2BOrder (.before n') (.before n)
  | after {n' n} : n' < n → F2BOrder (.after n') (.after n)
  | switch (n' n) : F2BOrder (.before n') (.after n)

/-- CompCert's `wf_f2b_order`. -/
private theorem f2bOrder_wf : WellFounded F2BOrder := by
  have beforeAcc : ∀ n, Acc F2BOrder (.before n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        constructor
        intro idx hidx
        cases hidx with
        | before hlt => exact ih _ hlt
  have afterAcc : ∀ n, Acc F2BOrder (.after n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        constructor
        intro idx hidx
        cases hidx with
        | after hlt => exact ih _ hlt
        | switch => exact beforeAcc _
  exact ⟨fun idx => by cases idx with
    | before n => exact beforeAcc n
    | after n => exact afterAcc n⟩

/-- CompCert's `f2b_match_states`. -/
private inductive F2BMatch (S : ForwardSimulation L₁ L₂) :
    F2BIndex → L₁.State → L₂.State → Prop where
  | matched {i s₁ s₂} :
      S.matchState i s₁ s₂ → F2BMatch S (.after 0) s₁ s₂
  | before {n s₁ t s₁' s₂b s₂ s₂a i} :
      L₁.step s₁ t s₁' → t ≠ [] →
      Star L₂.step s₂b [] s₂ →
      StarN L₂.step n s₂ t s₂a →
      S.matchState i s₁ s₂b →
      F2BMatch S (.before n) s₁ s₂
  | after {n s₂ s₂a s₁ i} :
      StarN L₂.step (n + 1) s₂ [] s₂a →
      S.matchState i s₁ s₂a →
      F2BMatch S (.after (n + 1)) s₁ s₂

/-- CompCert's `f2b_match_after'`. -/
private theorem f2bMatchAfter {S : ForwardSimulation L₁ L₂} {n s₂ s₂a s₁ i}
    (h : StarN L₂.step n s₂ [] s₂a) (hm : S.matchState i s₁ s₂a) :
    F2BMatch S (.after n) s₁ s₂ := by
  cases n with
  | zero =>
      cases h
      exact .matched hm
  | succ n => exact .after h hm

private theorem plusInv {State : Type u} {step : State → Trace → State → Prop}
    {s t s'} (h : Plus step s t s') :
    ∃ sx ta tb, step s ta sx ∧ Star step sx tb s' ∧ t = ta ++ tb := by
  cases h with
  | left hs htail => exact ⟨_, _, _, hs, htail, rfl⟩

/-- A single-event trace whose first part is nonempty has an empty rest. -/
private theorem restNil {t₁ t₂ : Trace} (hlen : (t₁ ++ t₂).length ≤ 1) (h₁ : t₁ ≠ []) :
    t₂ = [] := by
  apply List.eq_nil_of_length_eq_zero
  have : t₁.length ≠ 0 := fun h => h₁ (List.eq_nil_of_length_eq_zero h)
  simp only [List.length_append] at hlen
  omega

/-- The target, re-run along a source step replayed by receptiveness, takes
the given non-silent step first. -/
private theorem replayFirst {ge₂ : Senv} (D : DeterminateAt L₂ ge₂)
    {s₂ t s₂' s₂''} (hstep : L₂.step s₂ t s₂') (ht : t ≠ [])
    (hstar : Star L₂.step s₂ t s₂'') : Star L₂.step s₂' [] s₂'' := by
  cases hstar with
  | refl => exact absurd rfl ht
  | @step _ sy _ tc td hfirst htail =>
      by_cases htc : tc = []
      · subst htc
        exact absurd (D.stepAgainstSilent hstep hfirst).1 ht
      · have htd : td = [] := restNil (D.singleEvents _ _ _ hstep) htc
        subst htd
        simp only [List.append_nil] at hstep htail ⊢
        rw [D.stepState hstep hfirst]
        exact htail

/-- CompCert's `f2b_simulation_step`. -/
private theorem f2bSimulationStep {ge₁ ge₂ : Senv} (S : ForwardSimulation L₁ L₂)
    (R : ReceptiveAt L₁ ge₁) (D : DeterminateAt L₂ ge₂)
    (hpub : ∀ id, ge₂.publicSymbol id = ge₁.publicSymbol id)
    {idx s₁ s₂ t s₂'}
    (hstep₂ : L₂.step s₂ t s₂')
    (hm : F2BMatch S idx s₁ s₂) (hsafe : L₁.Safe s₁) :
    ∃ idx' s₁',
      (Plus L₁.step s₁ t s₁' ∨ (Star L₁.step s₁ t s₁' ∧ F2BOrder idx' idx)) ∧
      F2BMatch S idx' s₁' s₂' := by
  cases hm with
  | matched hm =>
      cases f2bProgress S hm hsafe with
      | final _ _ hf₂ => exact absurd hstep₂ (D.finalNostep _ _ hf₂ _ _)
      | @step s₁pre t₁ s₁post s₂end i₁ i₂ hpre hstep₁ hplus hmPre hmPost =>
          obtain ⟨sx, ta, tb, hfirst, htail, htrace⟩ := plusInv hplus
          subst htrace
          rcases f2bDeterminacyInv D hpub hfirst hstep₂ with
            ⟨hta, ht, hsx⟩ | ⟨hta, ht, hmt⟩
          · subst hta ht hsx
            obtain ⟨n, hn⟩ := StarN.exists_of_star htail
            by_cases htb : tb = []
            · subst htb
              refine ⟨.after n, _, .inl ?_, f2bMatchAfter hn hmPost⟩
              simpa using hpre.transPlus (Plus.one hstep₁)
            · refine ⟨.before n, s₁pre, .inr ⟨hpre, .switch n 0⟩, ?_⟩
              exact .before (by simpa using hstep₁) htb (Star.one hfirst) hn hmPre
          · have htb : tb = [] := restNil (R.singleEvents _ _ _ hstep₁) hta
            subst htb
            simp only [List.append_nil] at hstep₁
            obtain ⟨s₁r, hstep₁r⟩ := R.receptive _ _ _ _ hstep₁ hmt
            obtain ⟨ir, s₂r, hplusr, hmr⟩ := simulationNotE0 S hstep₁r ht hmPre
            have hrest := replayFirst D hstep₂ ht hplusr.toStar
            obtain ⟨n, hn⟩ := StarN.exists_of_star hrest
            refine ⟨.after n, s₁r, .inl ?_, f2bMatchAfter hn hmr⟩
            simpa using hpre.transPlus (Plus.one hstep₁r)
  | @before n _ t₁ s₁' s₂b _ s₂a i hstep₁ hne hprefix hrem hmBase =>
      cases n with
      | zero =>
          cases hrem
          exact absurd rfl hne
      | succ n =>
          obtain ⟨sx, ta, tb, hfirst, htail, htrace⟩ := StarN.succ_inv hrem
          subst htrace
          rcases f2bDeterminacyInv D hpub hfirst hstep₂ with
            ⟨hta, ht, hsx⟩ | ⟨hta, ht, hmt⟩
          · subst hta ht hsx
            refine ⟨.before n, s₁, .inr ⟨Star.refl _, .before (Nat.lt_succ_self n)⟩, ?_⟩
            exact .before hstep₁ hne (by simpa using hprefix.trans (Star.one hfirst))
              (by simpa using htail) hmBase
          · have htb : tb = [] := restNil (R.singleEvents _ _ _ hstep₁) hta
            subst htb
            simp only [List.append_nil] at hstep₁
            obtain ⟨s₁r, hstep₁r⟩ := R.receptive _ _ _ _ hstep₁ hmt
            obtain ⟨ir, s₂r, hplusr, hmr⟩ := simulationNotE0 S hstep₁r ht hmBase
            have hfrom := f2bDeterminacyStar D hprefix hstep₂ ht hplusr.toStar
            have hrest := replayFirst D hstep₂ ht hfrom
            obtain ⟨m, hm⟩ := StarN.exists_of_star hrest
            exact ⟨.after m, s₁r, .inl (Plus.one hstep₁r), f2bMatchAfter hm hmr⟩
  | @after n _ s₂a _ i hrem hmEnd =>
      obtain ⟨sx, ta, tb, hfirst, htail, htrace⟩ := StarN.succ_inv hrem
      obtain ⟨hta, htb⟩ := List.append_eq_nil_iff.mp htrace.symm
      subst hta htb
      rcases f2bDeterminacyInv D hpub hfirst hstep₂ with
        ⟨_, ht, hsx⟩ | ⟨hta, _, _⟩
      · subst ht hsx
        exact ⟨.after n, s₁, .inr ⟨Star.refl _, .after (Nat.lt_succ_self n)⟩,
          f2bMatchAfter htail hmEnd⟩
      · exact absurd rfl hta

/-- **CompCert's `forward_to_backward_simulation`.**  A forward simulation
from a receptive semantics to a determinate one, whose target preserves the
public symbols of the source, is a backward simulation. -/
def toBackwardAt {ge₁ ge₂ : Senv} (S : ForwardSimulation L₁ L₂)
    (R : ReceptiveAt L₁ ge₁) (D : DeterminateAt L₂ ge₂)
    (hpub : ∀ id, ge₂.publicSymbol id = ge₁.publicSymbol id) :
    BackwardSimulation L₁ L₂ where
  Index := F2BIndex
  order := F2BOrder
  order_wf := f2bOrder_wf
  matchState := F2BMatch S
  initial_exists := by
    intro s₁ hi₁
    obtain ⟨_, s₂, hi₂, _⟩ := S.match_initial s₁ hi₁
    exact ⟨s₂, hi₂⟩
  match_initial := by
    intro s₁ s₂ hi₁ hi₂
    obtain ⟨i, s₂', hi₂', hm⟩ := S.match_initial s₁ hi₁
    have heq := D.initialUnique s₂' s₂ hi₂' hi₂
    subst s₂'
    exact ⟨.after 0, s₁, hi₁, .matched hm⟩
  match_final := by
    intro idx s₁ s₂ result hm hsafe hf₂
    cases hm with
    | matched hm =>
        cases f2bProgress S hm hsafe with
        | final hpre hf₁ hf₂' =>
            have hr := D.finalUnique s₂ _ result hf₂' hf₂
            subst result
            exact ⟨_, hpre, hf₁⟩
        | step _ _ hplus _ _ =>
            cases hplus with
            | left hfirst _ => exact absurd hfirst (D.finalNostep s₂ result hf₂ _ _)
    | @before n _ _ _ _ _ _ _ _ hne _ hrem _ =>
        cases n with
        | zero =>
            cases hrem
            exact absurd rfl hne
        | succ n =>
            obtain ⟨_, _, _, hfirst, _⟩ := StarN.succ_inv hrem
            exact absurd hfirst (D.finalNostep s₂ result hf₂ _ _)
    | after hrem _ =>
        obtain ⟨_, _, _, hfirst, _⟩ := StarN.succ_inv hrem
        exact absurd hfirst (D.finalNostep s₂ result hf₂ _ _)
  progress := by
    intro idx s₁ s₂ hm hsafe
    cases hm with
    | matched hm =>
        cases f2bProgress S hm hsafe with
        | final _ _ hf₂ => exact .inl ⟨_, hf₂⟩
        | step _ _ hplus _ _ =>
            cases hplus with
            | left hfirst _ => exact .inr ⟨_, _, hfirst⟩
    | @before n _ _ _ _ _ _ _ _ hne _ hrem _ =>
        cases n with
        | zero =>
            cases hrem
            exact absurd rfl hne
        | succ n =>
            obtain ⟨_, _, _, hfirst, _⟩ := StarN.succ_inv hrem
            exact .inr ⟨_, _, hfirst⟩
    | after hrem _ =>
        obtain ⟨_, _, _, hfirst, _⟩ := StarN.succ_inv hrem
        exact .inr ⟨_, _, hfirst⟩
  simulate := by
    intro idx s₂ t s₂' s₁ hstep hm hsafe
    exact f2bSimulationStep S R D hpub hstep hm hsafe

/-- The conversion used by CompCert's `Compiler.v` for a source whose steps
may emit several events: factor the forward simulation through the atomic
presentation of the source (`factor_forward_simulation`), which is receptive
when the source is strongly receptive (`atomic_receptive`), then apply
`forward_to_backward_simulation`. -/
def toBackwardStrongAt {ge₁ ge₂ : Senv} (S : ForwardSimulation L₁ L₂)
    (R : StronglyReceptiveAt L₁ ge₁) (D : DeterminateAt L₂ ge₂)
    (hpub : ∀ id, ge₂.publicSymbol id = ge₁.publicSymbol id) :
    BackwardSimulation (atomic L₁) L₂ :=
  toBackwardAt (S.factorAtomic D.singleEvents) (Atomic.receptiveAt L₁ R) D hpub

/-- Finite-execution reflection through `toBackwardStrongAt`: a terminating
target execution is a terminating execution of the original (non-atomic)
source, for a source whose initial states are safe along every execution. -/
theorem reflectsTerminatesStrongAt {ge₁ ge₂ : Senv} (S : ForwardSimulation L₁ L₂)
    (R : StronglyReceptiveAt L₁ ge₁) (D : DeterminateAt L₂ ge₂)
    (hpub : ∀ id, ge₂.publicSymbol id = ge₁.publicSymbol id)
    (initialExists : ∃ source, L₁.initialState source)
    (initialSafe : ∀ source, L₁.initialState source → L₁.SafeAlong source)
    {trace : Trace} {result : I32} :
    Terminates L₂ trace result → Terminates L₁ trace result := by
  intro hterm
  have hatomicInit : ∃ source, (atomic L₁).initialState source := by
    obtain ⟨source, hi⟩ := initialExists
    exact ⟨([], source), hi, rfl⟩
  have hatomicSafe : ∀ source, (atomic L₁).initialState source →
      (atomic L₁).SafeAlong source := by
    rintro ⟨buffer, source⟩ ⟨hi, hbuffer⟩
    change buffer = [] at hbuffer
    subst buffer
    exact Atomic.safeAlong (StronglyReceptive.ofWellBehaved R.wellBehaved)
      (initialSafe source hi)
  exact Atomic.reflectsTerminates
    ((toBackwardStrongAt S R D hpub).reflectsTerminates hatomicInit hatomicSafe hterm)

end ForwardToBackward

end ForwardSimulation

end Smallstep
end CompCert
