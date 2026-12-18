/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Clight.v` of CompCert 3.17.

Original notice of CompCert 3.17 `cfrontend/Clight.v`, verbatim:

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
from 2026-09-26 to 2026-11-11 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.ClightRelProof
import CompCert.Cfrontend.ClightSmallstepProof
import CompCert.Common.SmallstepDeterminacy

/-!
# Determinacy of the relational Clight semantics

The only non-functional component of a Clight transition is the externally
provided call semantics.  From CompCert's `external_call_determ`
(`externalCall_determ`, from `ExtSpec.ReceptiveDeterminate`) this module
derives CompCert's `Clight.semantics_determinate` for both function-entry
conventions: two transitions from the same state have traces matching up to
`CompCert.MatchTraces`, and the same successor when the traces are equal
(`Clight.semantics1Determinate`, `Clight.semantics2Determinate`).

It also keeps `ExternalCallDeterminate`, the exact-trace determinacy of all
external calls at all symbol environments that the backward theorems of the
port used to assume.  That property is unsatisfiable
(`externalCallDeterminate_false`): two volatile loads from a volatile block
may read different values, hence produce different traces.
-/

namespace CompCert

/-- Exact-trace determinacy of every external call at every symbol
environment.  **Unsatisfiable** (`externalCallDeterminate_false`); CompCert's
`external_call_determ` only gives `match_traces` on the traces
(`externalCall_determ`).  Kept for reference: it was the hypothesis of the
port's backward theorems before they were restated with
`ExtSpec.ReceptiveDeterminate`.  Being false, it implies anything; no
theorem should take it as a hypothesis or derive another hypothesis from it
(that would make the theorem vacuous again). -/
def ExternalCallDeterminate (S : ExtSpec) : Prop :=
  ∀ ef ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂,
    externalCall S ef ge vargs m t₁ vres₁ m₁ →
    externalCall S ef ge vargs m t₂ vres₂ m₂ →
    t₁ = t₂ ∧ vres₁ = vres₂ ∧ m₁ = m₂

/-- **`ExternalCallDeterminate S` is false for every `S`.**  In a symbol
environment where block `1` is volatile and named, a volatile load of a
32-bit integer may read `0` or `1`, with two different traces. -/
theorem externalCallDeterminate_false (S : ExtSpec) : ¬ ExternalCallDeterminate S := by
  intro h
  let ge : Senv := ⟨fun _ => some 1, fun _ => true, fun _ => none, fun _ => true, 2⟩
  have h0 : externalCall S (.EF_vload .Mint32) ge [.Vptr 1 0] Mem.empty
      [.Event_vload .Mint32 1 0 (.EVint 0)] (Val.loadResult .Mint32 (.Vint 0)) Mem.empty :=
    .volatile_load_sem_intro _ _ _ _ _ (.volatile_load_vol _ _ _ _ 1 _ _ rfl rfl (.ev_match_int _))
  have h1 : externalCall S (.EF_vload .Mint32) ge [.Vptr 1 0] Mem.empty
      [.Event_vload .Mint32 1 0 (.EVint 1)] (Val.loadResult .Mint32 (.Vint 1)) Mem.empty :=
    .volatile_load_sem_intro _ _ _ _ _ (.volatile_load_vol _ _ _ _ 1 _ _ rfl rfl (.ev_match_int _))
  have := (h _ _ _ _ _ _ _ _ _ _ h0 h1).1
  simp at this

namespace ClightRel

def FunctionEntryDeterminate (entry : FunctionEntry) : Prop :=
  ∀ ge f vargs m e₁ le₁ m₁ e₂ le₂ m₂,
    entry ge f vargs m e₁ le₁ m₁ →
    entry ge f vargs m e₂ le₂ m₂ →
    e₁ = e₂ ∧ le₁ = le₂ ∧ m₁ = m₂

theorem functionEntry1_determinate : FunctionEntryDeterminate FunctionEntry1 := by
  intro ge f vargs m e₁ le₁ m₁ e₂ le₂ m₂ h₁ h₂
  cases h₁ with
  | function_entry1_intro ma₁ _ ha₁ hb₁ hle₁ =>
      cases h₂ with
      | function_entry1_intro ma₂ _ ha₂ hb₂ hle₂ =>
          obtain ⟨rfl, rfl⟩ := allocVariables_deterministic ha₁ ha₂
          have hm : m₁ = m₂ := bindParameters_deterministic hb₁ hb₂
          exact ⟨rfl, hle₁.trans hle₂.symm, hm⟩

theorem functionEntry2_determinate : FunctionEntryDeterminate FunctionEntry2 := by
  intro ge f vargs m e₁ le₁ m₁ e₂ le₂ m₂ h₁ h₂
  cases h₁ with
  | function_entry2_intro _ _ _ ha₁ hle₁ =>
      cases h₂ with
      | function_entry2_intro _ _ _ ha₂ hle₂ =>
          obtain ⟨rfl, rfl⟩ := allocVariables_deterministic ha₁ ha₂
          have hle : le₁ = le₂ := by grind
          exact ⟨rfl, hle, rfl⟩

set_option maxHeartbeats 1000000 in
/-- Determinacy of one Clight transition up to `MatchTraces`, given
`external_call_determ` at the program's symbol environment. -/
theorem step_determinate {S : ExtSpec} {ge : GlobalEnv}
    (hExternal : ExternalCallDetermAt S (ge : Senv))
    {entry : FunctionEntry}
    (hEntry : FunctionEntryDeterminate entry)
    {source : State} {t₁ t₂ : Trace} {target₁ target₂ : State}
    (h₁ : Step S ge entry source t₁ target₁)
    (h₂ : Step S ge entry source t₂ target₂) :
    MatchTraces (ge : Senv) t₁ t₂ ∧ (t₁ = t₂ → target₁ = target₂) := by
  unfold ExternalCallDetermAt at hExternal
  unfold FunctionEntryDeterminate at hEntry
  cases h₁ <;> cases h₂ <;> (try simp only [reduceCtorEq, or_self, IsCallCont] at *)
  case step_builtin.step_builtin =>
    grind [MatchTraces.e0, evalExprlist_deterministic]
  case step_internal_function.step_internal_function =>
    grind [MatchTraces.e0]
  case step_external_function.step_external_function =>
    grind [MatchTraces.e0]
  all_goals
    clear hExternal hEntry
    grind [IsCallCont, MatchTraces.e0, evalExpr_deterministic, evalLvalue_deterministic,
      evalExprlist_deterministic, assignLoc_deterministic]

theorem initialState_unique {p : Clight.Program} {s₁ s₂ : State}
    (h₁ : InitialState p s₁) (h₂ : InitialState p s₂) : s₁ = s₂ := by
  cases h₁
  cases h₂
  grind

theorem finalState_nostep {S : ExtSpec} {ge : GlobalEnv} {entry : FunctionEntry}
    {s : State} {r : I32} (h : FinalState s r) :
    Smallstep.Semantics.Nostep
      { State := State, step := Step S ge entry,
        initialState := fun _ => False, finalState := FinalState } s := by
  intro t s' hs
  cases h
  cases hs

theorem finalState_unique {s : State} {r₁ r₂ : I32}
    (h₁ : FinalState s r₁) (h₂ : FinalState s r₂) : r₁ = r₂ := by
  cases h₁
  cases h₂
  rfl

end ClightRel

namespace Clight

/-- CompCert's `Clight.semantics_determinate` (function entry 1). -/
theorem semantics1Determinate (S : ExtSpec) (hExternal : S.ReceptiveDeterminate)
    (hSingle : S.SingleEvents) (p : Program) :
    Smallstep.DeterminateAt (semantics1 S p) (Genv.toSenv (Genv.globalenv p.toProgram)) where
  determ := by
    intro s t₁ s₁ t₂ s₂ h₁ h₂
    exact ClightRel.step_determinate
      (hExternal.determAt (Genv.globalenv_toSenv_wf p.toProgram))
      ClightRel.functionEntry1_determinate h₁ h₂
  singleEvents := semantics1_single_events S hSingle p
  initialUnique := by
    intro s₁ s₂ h₁ h₂
    exact ClightRel.initialState_unique h₁ h₂
  finalNostep := by
    intro s r hf t s' hs
    exact ClightRel.finalState_nostep hf t s' hs
  finalUnique := by
    intro s r₁ r₂ h₁ h₂
    exact ClightRel.finalState_unique h₁ h₂

/-- CompCert's `Clight.semantics_determinate` (function entry 2). -/
theorem semantics2Determinate (S : ExtSpec) (hExternal : S.ReceptiveDeterminate)
    (hSingle : S.SingleEvents) (p : Program) :
    Smallstep.DeterminateAt (semantics2 S p) (Genv.toSenv (Genv.globalenv p.toProgram)) where
  determ := by
    intro s t₁ s₁ t₂ s₂ h₁ h₂
    exact ClightRel.step_determinate
      (hExternal.determAt (Genv.globalenv_toSenv_wf p.toProgram))
      ClightRel.functionEntry2_determinate h₁ h₂
  singleEvents := semantics2_single_events S hSingle p
  initialUnique := by
    intro s₁ s₂ h₁ h₂
    exact ClightRel.initialState_unique h₁ h₂
  finalNostep := by
    intro s r hf t s' hs
    exact ClightRel.finalState_nostep hf t s' hs
  finalUnique := by
    intro s r₁ r₂ h₁ h₂
    exact ClightRel.finalState_unique h₁ h₂

end Clight
end CompCert
