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
from 2026-09-26 to 2026-10-27 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.Events

/-!
# Small-step transition systems and simulations

This file is the proof-oriented core of CompCert's `common/Smallstep.v`.
Global environments are captured in the `step` field of `Semantics`; this keeps
the interface independent of a particular `Genv` representation while retaining
the transition traces and simulation diagrams used by CompCert.
-/

namespace CompCert
namespace Smallstep

universe u v w

/-- Zero or more transitions, with concatenation of their observable traces. -/
inductive Star {State : Type u} (step : State → Trace → State → Prop) :
    State → Trace → State → Prop where
  | refl (s) : Star step s [] s
  | step {s₁ s₂ s₃ t₁ t₂} :
      step s₁ t₁ s₂ → Star step s₂ t₂ s₃ →
      Star step s₁ (t₁ ++ t₂) s₃

/-- One or more transitions. -/
inductive Plus {State : Type u} (step : State → Trace → State → Prop) :
    State → Trace → State → Prop where
  | left {s₁ s₂ s₃ t₁ t₂} :
      step s₁ t₁ s₂ → Star step s₂ t₂ s₃ →
      Plus step s₁ (t₁ ++ t₂) s₃

/-- A finite transition sequence indexed by its exact number of steps. -/
inductive StarN {State : Type u} (step : State → Trace → State → Prop) :
    Nat → State → Trace → State → Prop where
  | zero (s) : StarN step 0 s [] s
  | succ {n s₁ s₂ s₃ t₁ t₂} :
      step s₁ t₁ s₂ → StarN step n s₂ t₂ s₃ →
      StarN step (n + 1) s₁ (t₁ ++ t₂) s₃

namespace StarN

theorem toStar {State : Type u} {step : State → Trace → State → Prop}
    {n s₁ t s₂} (h : StarN step n s₁ t s₂) : Star step s₁ t s₂ := by
  induction h with
  | zero => exact Star.refl _
  | succ hs _ ih => exact Star.step hs ih

theorem exists_of_star {State : Type u} {step : State → Trace → State → Prop}
    {s₁ t s₂} (h : Star step s₁ t s₂) :
    ∃ n, StarN step n s₁ t s₂ := by
  induction h with
  | refl => exact ⟨0, .zero _⟩
  | step hs _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .succ hs hn⟩

theorem succ_inv {State : Type u} {step : State → Trace → State → Prop}
    {n s₁ trace s₃} (h : StarN step (n + 1) s₁ trace s₃) :
    ∃ s₂ t₁ t₂, step s₁ t₁ s₂ ∧ StarN step n s₂ t₂ s₃ ∧
      trace = t₁ ++ t₂ := by
  cases h with
  | succ hs htail => exact ⟨_, _, _, hs, htail, rfl⟩

end StarN

namespace Star

theorem one {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ : State} {t : Trace} (h : step s₁ t s₂) :
    Star step s₁ t s₂ := by
  simpa using Star.step h (Star.refl s₂)

/-- Two consecutive transitions. -/
theorem two {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ : State} {t₁ t₂ : Trace}
    (h₁ : step s₁ t₁ s₂) (h₂ : step s₂ t₂ s₃) :
    Star step s₁ (t₁ ++ t₂) s₃ :=
  Star.step h₁ (Star.one h₂)

/-- A transition followed by zero or more transitions. -/
theorem left {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ : State} {t₁ t₂ : Trace}
    (h₁ : step s₁ t₁ s₂) (h₂ : Star step s₂ t₂ s₃) :
    Star step s₁ (t₁ ++ t₂) s₃ :=
  Star.step h₁ h₂

theorem trans {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ : State} {t₁ t₂ : Trace}
    (h₁ : Star step s₁ t₁ s₂) (h₂ : Star step s₂ t₂ s₃) :
    Star step s₁ (t₁ ++ t₂) s₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs hstar ih =>
      simpa [List.append_assoc] using Star.step hs (ih h₂)

theorem right {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ : State} {t₁ t₂ : Trace}
    (h₁ : Star step s₁ t₁ s₂) (h₂ : step s₂ t₂ s₃) :
    Star step s₁ (t₁ ++ t₂) s₃ :=
  h₁.trans (Star.one h₂)

/-- Elimination principle specialized to a sequence whose whole trace is empty. -/
theorem e0_induction {State : Type u} {step : State → Trace → State → Prop}
    (P : State → State → Prop)
    (hrefl : ∀ s, P s s)
    (hstep : ∀ s₁ s₂ s₃, step s₁ [] s₂ → P s₂ s₃ → P s₁ s₃)
    {s₁ s₂ : State} (h : Star step s₁ [] s₂) : P s₁ s₂ := by
  generalize ht : ([] : Trace) = t at h
  induction h with
  | refl => exact hrefl _
  | @step s₁ sx s₂ t₁ t₂ hs htail ih =>
      have happ : t₁ ++ t₂ = [] := ht.symm
      obtain ⟨ht₁, ht₂⟩ := List.append_eq_nil_iff.mp happ
      subst t₁
      subst t₂
      exact hstep _ _ _ hs (ih rfl)

/-- Concatenation of two silent transition sequences. -/
theorem transE0 {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ : State}
    (h₁ : Star step s₁ [] s₂) (h₂ : Star step s₂ [] s₃) :
    Star step s₁ [] s₃ := by
  simpa using h₁.trans h₂

/-- A star is either reflexive or contains at least one transition. -/
theorem reflOrPlus {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ : State} {t : Trace} (h : Star step s₁ t s₂) :
    (s₂ = s₁ ∧ t = []) ∨ Plus step s₁ t s₂ := by
  cases h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | step hs htail => exact .inr (.left hs htail)

end Star

namespace Plus

theorem one {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ : State} {t : Trace} (h : step s₁ t s₂) :
    Plus step s₁ t s₂ := by
  simpa using Plus.left h (Star.refl s₂)

/-- Two consecutive transitions. -/
theorem two {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ : State} {t₁ t₂ : Trace}
    (h₁ : step s₁ t₁ s₂) (h₂ : step s₂ t₂ s₃) :
    Plus step s₁ (t₁ ++ t₂) s₃ :=
  @Plus.left State step s₁ s₂ s₃ t₁ t₂ h₁ (Star.one h₂)

/-- Three consecutive transitions. -/
theorem three {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ s₄ : State} {t₁ t₂ t₃ : Trace}
    (h₁ : step s₁ t₁ s₂) (h₂ : step s₂ t₂ s₃)
    (h₃ : step s₃ t₃ s₄) :
    Plus step s₁ (t₁ ++ t₂ ++ t₃) s₄ := by
  simpa [List.append_assoc] using
    (@Plus.left State step s₁ s₂ s₄ t₁ (t₂ ++ t₃) h₁
      (@Star.step State step s₂ s₃ s₄ t₂ t₃ h₂ (Star.one h₃)))

/-- Four consecutive transitions. -/
theorem four {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ s₄ s₅ : State} {t₁ t₂ t₃ t₄ : Trace}
    (h₁ : step s₁ t₁ s₂) (h₂ : step s₂ t₂ s₃)
    (h₃ : step s₃ t₃ s₄) (h₄ : step s₄ t₄ s₅) :
    Plus step s₁ (t₁ ++ t₂ ++ t₃ ++ t₄) s₅ := by
  simpa [List.append_assoc] using
    (@Plus.left State step s₁ s₂ s₅ t₁ (t₂ ++ (t₃ ++ t₄)) h₁
      (@Star.step State step s₂ s₃ s₅ t₂ (t₃ ++ t₄) h₂
        (@Star.step State step s₃ s₄ s₅ t₃ t₄ h₃ (Star.one h₄))))

theorem toStar {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ : State} {t : Trace} (h : Plus step s₁ t s₂) :
    Star step s₁ t s₂ := by
  cases h with
  | left hs hstar => exact Star.step hs hstar

theorem transStar {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ : State} {t₁ t₂ : Trace}
    (h₁ : Plus step s₁ t₁ s₂) (h₂ : Star step s₂ t₂ s₃) :
    Plus step s₁ (t₁ ++ t₂) s₃ := by
  cases h₁ with
  | left hs hstar =>
      exact (List.append_assoc _ _ _).symm ▸ Plus.left hs (hstar.trans h₂)

theorem trans {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ : State} {t₁ t₂ : Trace}
    (h₁ : Plus step s₁ t₁ s₂) (h₂ : Plus step s₂ t₂ s₃) :
    Plus step s₁ (t₁ ++ t₂) s₃ :=
  h₁.transStar h₂.toStar

/-- Zero or more transitions followed by one or more transitions. -/
theorem starTrans {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ : State} {t₁ t₂ : Trace}
    (h₁ : Star step s₁ t₁ s₂) (h₂ : Plus step s₂ t₂ s₃) :
    Plus step s₁ (t₁ ++ t₂) s₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs htail ih =>
      simpa [List.append_assoc] using Plus.left hs (htail.trans h₂.toStar)

/-- A positive sequence followed by a silent sequence. -/
theorem transStarE0 {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ : State} {t : Trace}
    (h₁ : Plus step s₁ t s₂) (h₂ : Star step s₂ [] s₃) :
    Plus step s₁ t s₃ := by
  simpa using h₁.transStar h₂

/-- A silent sequence followed by a positive sequence. -/
theorem starE0Trans {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ : State} {t : Trace}
    (h₁ : Star step s₁ [] s₂) (h₂ : Plus step s₂ t s₃) :
    Plus step s₁ t s₃ := by
  simpa using Plus.starTrans h₁ h₂

/-- Decompose a nonempty silent sequence into its first silent step and tail. -/
theorem e0_decompose {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ : State} (h : Plus step s₁ [] s₂) :
    ∃ sx, step s₁ [] sx ∧ Star step sx [] s₂ := by
  generalize ht : ([] : Trace) = t at h
  cases h with
  | left hs htail =>
      have happ := ht.symm
      simp only [List.append_eq_nil_iff] at happ
      rcases happ with ⟨ht₁, ht₂⟩
      subst_vars
      exact ⟨_, hs, htail⟩

end Plus

namespace Star

/-- Alias in the `Star` namespace for a star followed by a plus. -/
theorem transPlus {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ s₃ : State} {t₁ t₂ : Trace}
    (h₁ : Star step s₁ t₁ s₂) (h₂ : Plus step s₂ t₂ s₃) :
    Plus step s₁ (t₁ ++ t₂) s₃ :=
  Plus.starTrans h₁ h₂

/-- A one-event star consists of silent steps, one transition carrying the
event, then more silent steps. -/
theorem traceOneSplit {State : Type u} {step : State → Trace → State → Prop}
    {s₁ s₂ : State} {t : Trace} (h : Star step s₁ t s₂)
    (hlen : t.length = 1) :
    ∃ sx sy, Star step s₁ [] sx ∧ step sx t sy ∧ Star step sy [] s₂ := by
  induction h with
  | refl => simp at hlen
  | @step s₁ sx s₂ t₁ t₂ hs htail ih =>
      simp only [List.length_append] at hlen
      by_cases ht₁ : t₁ = []
      · subst t₁
        simp only [List.length_nil, Nat.zero_add] at hlen
        obtain ⟨sy, sz, hp, hv, hsuf⟩ := ih hlen
        exact ⟨sy, sz, Star.left hs hp, hv, hsuf⟩
      · have hpos : 1 ≤ t₁.length := Nat.one_le_iff_ne_zero.mpr (fun hz => ht₁ (List.eq_nil_of_length_eq_zero hz))
        have ht₂len : t₂.length = 0 := by omega
        have ht₁len : t₁.length = 1 := by omega
        have ht₂ : t₂ = [] := List.eq_nil_of_length_eq_zero ht₂len
        subst t₂
        exact ⟨s₁, sx, Star.refl _, by simpa using hs, by simpa using htail⟩

/-- In a single-event semantics, split a nonempty trace after its first
observable event. -/
theorem headSplit {State : Type u} {step : State → Trace → State → Prop}
    (single : ∀ s t s', step s t s' → t.length ≤ 1)
    {s s' : State} {ev : Event} {tail : Trace}
    (h : Star step s (ev :: tail) s') :
    ∃ sx, Plus step s [ev] sx ∧ Star step sx tail s' := by
  generalize ht : ev :: tail = trace at h
  induction h with
  | refl => simp at ht
  | @step s sx s' t₁ t₂ hs hrest ih =>
      have hlen := single _ _ _ hs
      cases t₁ with
      | nil =>
          simp only [List.nil_append] at ht
          obtain ⟨sy, hp, htail⟩ := ih ht
          exact ⟨sy, Plus.left hs hp.toStar, htail⟩
      | cons ev₁ rest₁ =>
          have hrest₁ : rest₁ = [] := by
            simp only [List.length_cons] at hlen
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst rest₁
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          exact ⟨sx, Plus.one hs, hrest⟩

end Star

/-- A transition semantics.  The global environment is closed over by `step`. -/
structure Semantics where
  State : Type u
  step : State → Trace → State → Prop
  initialState : State → Prop
  finalState : State → I32 → Prop

/-- A terminating execution, including its complete observable trace and
integer result. -/
def Terminates (L : Semantics.{u}) (trace : Trace) (result : I32) : Prop :=
  ∃ initial final,
    L.initialState initial ∧
    Star L.step initial trace final ∧
    L.finalState final result

namespace Semantics

def Nostep (L : Semantics) (s : L.State) : Prop :=
  ∀ t s', ¬ L.step s t s'

/-- Every individual transition emits at most one observable event.
This is CompCert's `single_events` predicate. -/
def SingleEvents (L : Semantics) : Prop :=
  ∀ s t s', L.step s t s' → t.length ≤ 1

def Safe (L : Semantics) (s : L.State) : Prop :=
  ∀ s', Star L.step s [] s' →
    (∃ r, L.finalState s' r) ∨ (∃ t s'', L.step s' t s'')

/-- Safety at every state reachable by an arbitrary observable trace.  This
is stronger than CompCert's local `Safe`, which only quantifies over silent
reachability. -/
def SafeAlong (L : Semantics) (s : L.State) : Prop :=
  ∀ trace s', Star L.step s trace s' → L.Safe s'

theorem safe_of_star {L : Semantics} {s s' : L.State}
    (h : Star L.step s [] s') (hs : L.Safe s) : L.Safe s' := by
  intro s'' h'
  exact hs s'' (by simpa using h.trans h')

theorem SafeAlong.atStart {L : Semantics} {s : L.State}
    (h : L.SafeAlong s) : L.Safe s :=
  h [] s (Star.refl s)

theorem SafeAlong.ofStar {L : Semantics} {s s' : L.State} {trace : Trace}
    (h : L.SafeAlong s) (hsteps : Star L.step s trace s') : L.SafeAlong s' := by
  intro suffix final htail
  exact h (trace ++ suffix) final (hsteps.trans htail)

end Semantics

/-- Top-level spelling matching CompCert's `single_events`. -/
abbrev SingleEvents (L : Semantics) : Prop := L.SingleEvents

/-- Exact trace compatibility, used by the exact-trace variant of the
receptiveness/determinacy theory below.

CompCert compares the traces of two transitions from the same state up to the
possible results of inputs (`match_traces`).  That relation is
`CompCert.MatchTraces ge` (`Common/EventsDeterminacy.lean`), and CompCert's
own `receptive`, `determinate`, `strongly_receptive` and
`forward_to_backward_simulation` are ported up to it in
`Common/SmallstepDeterminacy.lean` (`ReceptiveAt`, `DeterminateAt`,
`StronglyReceptiveAt`, `ForwardSimulation.toBackwardAt`); the pipeline's
backward theorems use those.  The exact variant here (trace equality) is
sound but its determinacy cannot hold for a semantics with inputs at every
symbol environment (`externalCallDeterminate_false`); it is used for
semantics known to be exactly determinate, e.g. by the verifier. -/
def MatchTraces (t₁ t₂ : Trace) : Prop := t₁ = t₂

/-- A semantics can replay a transition along any compatible trace.  With the
current exact trace model, the replay property is immediate for every
semantics; the single-event condition remains substantive. -/
structure Receptive (L : Semantics) : Prop where
  receptive : ∀ s t₁ s₁ t₂,
    L.step s t₁ s₁ → MatchTraces t₁ t₂ →
    ∃ s₂, L.step s t₂ s₂
  singleEvents : L.SingleEvents

namespace Receptive

/-- Under exact trace matching, single-event emission is the only additional
assumption needed for receptiveness. -/
theorem ofSingleEvents {L : Semantics} (h : L.SingleEvents) : Receptive L where
  receptive := by
    intro _ _ s₁ _ hs ht
    exact ⟨s₁, ht ▸ hs⟩
  singleEvents := h

end Receptive

/-- Determinacy of a transition semantics, specialized to exact traces
(CompCert's form up to `match_traces`: `DeterminateAt`). -/
structure Determinate (L : Semantics) : Prop where
  determ : ∀ s t₁ s₁ t₂ s₂,
    L.step s t₁ s₁ → L.step s t₂ s₂ →
    MatchTraces t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂)
  singleEvents : L.SingleEvents
  initialUnique : ∀ s₁ s₂,
    L.initialState s₁ → L.initialState s₂ → s₁ = s₂
  finalNostep : ∀ s r, L.finalState s r → L.Nostep s
  finalUnique : ∀ s r₁ r₂,
    L.finalState s r₁ → L.finalState s r₂ → r₁ = r₂

namespace Determinate

theorem stepTrace {L : Semantics} (D : Determinate L)
    {s t₁ s₁ t₂ s₂}
    (h₁ : L.step s t₁ s₁) (h₂ : L.step s t₂ s₂) :
    t₁ = t₂ :=
  (D.determ s t₁ s₁ t₂ s₂ h₁ h₂).1

theorem stepState {L : Semantics} (D : Determinate L)
    {s t s₁ s₂}
    (h₁ : L.step s t s₁) (h₂ : L.step s t s₂) :
    s₁ = s₂ :=
  (D.determ s t s₁ t s₂ h₁ h₂).2 rfl

/-- A transition competing with a silent transition is itself silent and has
the same successor. -/
theorem stepAgainstSilent {L : Semantics} (D : Determinate L)
    {s t s₁ s₂}
    (h₁ : L.step s t s₁) (h₂ : L.step s [] s₂) :
    t = [] ∧ s₁ = s₂ := by
  have ht := D.stepTrace h₁ h₂
  exact ⟨ht, (D.determ s t s₁ [] s₂ h₁ h₂).2 ht⟩

end Determinate

/-- Events that do not receive a result from the external world. -/
def OutputEvent : Event → Prop
  | .Event_vstore .. => True
  | .Event_annot .. => True
  | .Event_syscall .. => False
  | .Event_vload .. => False

/-- A trace made exclusively of output events. -/
def OutputTrace (t : Trace) : Prop := ∀ ev, ev ∈ t → OutputEvent ev

/-- A nonempty trace has only output events after its first event. -/
def WellBehavedTrace (t : Trace) : Prop :=
  match t with
    | [] => True
    | _ :: tail => OutputTrace tail

/-- Every transition has a well-behaved trace. -/
def WellBehavedTraces (L : Semantics) : Prop :=
  ∀ s t s', L.step s t s' → WellBehavedTrace t

/-- A source transition can adapt the first event of a nonempty trace.  Since
`MatchTraces` is exact in the current Lean model, this replay property follows
from the original transition; the well-behaved-tail condition is retained
from CompCert. -/
structure StronglyReceptive (L : Semantics) : Prop where
  receptive : ∀ s ev₁ tail₁ s₁ ev₂,
    L.step s (ev₁ :: tail₁) s₁ →
    MatchTraces [ev₁] [ev₂] →
    ∃ s₂ tail₂, L.step s (ev₂ :: tail₂) s₂
  wellBehaved : WellBehavedTraces L

namespace StronglyReceptive

theorem ofWellBehaved {L : Semantics} (h : WellBehavedTraces L) :
    StronglyReceptive L where
  receptive := by
    intro _ ev₁ tail₁ s₁ ev₂ hs hm
    simp only [MatchTraces, List.cons.injEq, and_true] at hm
    subst ev₂
    exact ⟨s₁, tail₁, hs⟩
  wellBehaved := h

end StronglyReceptive

/-- Single-event presentation of a semantics.  A nonempty original step emits
its first event immediately and buffers its tail; buffered output events are
then emitted one at a time. -/
inductive AtomicStep (L : Semantics.{u}) :
    (Trace × L.State) → Trace → (Trace × L.State) → Prop where
  | silent {s s'} :
      L.step s [] s' → AtomicStep L ([], s) [] ([], s')
  | start {s ev tail s'} :
      L.step s (ev :: tail) s' → AtomicStep L ([], s) [ev] (tail, s')
  | emit {ev tail s} :
      OutputTrace (ev :: tail) → AtomicStep L (ev :: tail, s) [ev] (tail, s)

/-- The atomic, single-event presentation of `L`. -/
def atomic (L : Semantics.{u}) : Semantics where
  State := Trace × L.State
  step := AtomicStep L
  initialState s := L.initialState s.2 ∧ s.1 = []
  finalState s r := L.finalState s.2 r ∧ s.1 = []

namespace Atomic

theorem singleEvents (L : Semantics) : (atomic L).SingleEvents := by
  intro _ t _ h
  cases h <;> simp

theorem receptive (L : Semantics) (_h : StronglyReceptive L) :
    Receptive (atomic L) :=
  Receptive.ofSingleEvents (singleEvents L)

/-- One atomic step preserves the invariant saying that the emitted prefix
followed by the current buffer is an execution trace of the original
semantics. -/
private theorem stepInvariant {L : Semantics.{u}}
    {state state' : (atomic L).State} {t : Trace}
    (hstep : (atomic L).step state t state')
    {origin : L.State} {pref : Trace}
    (hinv : Star L.step origin (pref ++ state.1) state.2) :
    Star L.step origin ((pref ++ t) ++ state'.1) state'.2 := by
  cases hstep with
  | silent hs =>
      simpa [List.append_assoc] using hinv.trans (Star.one hs)
  | @start s ev tail s' hs =>
      simpa [List.append_assoc] using hinv.trans (Star.one hs)
  | @emit ev tail s _ =>
      simpa [List.append_assoc] using hinv

/-- Collapse an atomic execution into an original execution, accounting for
the still-buffered suffix at its endpoint. -/
theorem starToOriginal {L : Semantics.{u}}
    {start finish : (atomic L).State} {trace : Trace}
    (h : Star (atomic L).step start trace finish)
    {origin : L.State} {pref : Trace}
    (hinv : Star L.step origin (pref ++ start.1) start.2) :
    Star L.step origin ((pref ++ trace) ++ finish.1) finish.2 := by
  induction h generalizing pref with
  | refl => simpa
  | @step state next finish t₁ t₂ hs htail ih =>
      have hnext := stepInvariant hs hinv
      have hfinal := ih hnext
      simpa [List.append_assoc] using hfinal

/-- Atomic termination reflects to termination of the original semantics with
the same complete trace and result. -/
theorem reflectsTerminates {L : Semantics.{u}} {trace : Trace} {result : I32} :
    Terminates (atomic L) trace result → Terminates L trace result := by
  rintro ⟨⟨initialBuffer, initial⟩, ⟨finalBuffer, final⟩,
    ⟨hi, hiBuffer⟩, hsteps, ⟨hf, hfBuffer⟩⟩
  change initialBuffer = [] at hiBuffer
  change finalBuffer = [] at hfBuffer
  subst initialBuffer
  subst finalBuffer
  change L.initialState initial at hi
  change L.finalState final result at hf
  have horiginal := starToOriginal hsteps (origin := initial) (pref := [])
    (Star.refl initial)
  exact ⟨initial, final, hi, by simpa using horiginal, hf⟩

private theorem flush {L : Semantics.{u}} {buffer : Trace} {s : L.State}
    (hout : OutputTrace buffer) :
    Star (atomic L).step (buffer, s) buffer ([], s) := by
  change Star (AtomicStep L) (buffer, s) buffer ([], s)
  induction buffer with
  | nil => exact Star.refl _
  | cons ev tail ih =>
      have htail : OutputTrace tail := by
        intro event hmem
        exact hout event (List.mem_cons_of_mem ev hmem)
      simpa using Star.step (AtomicStep.emit hout) (ih htail)

/-- Expand one original transition into its single-event atomic execution. -/
theorem stepFromOriginal {L : Semantics.{u}} (hwb : WellBehavedTraces L)
    {s s' : L.State} {trace : Trace} (hstep : L.step s trace s') :
    Star (atomic L).step ([], s) trace ([], s') := by
  change Star (AtomicStep L) ([], s) trace ([], s')
  cases trace with
  | nil => exact Star.one (.silent hstep)
  | cons ev tail =>
      have hout : OutputTrace tail := hwb s (ev :: tail) s' hstep
      simpa using Star.step (AtomicStep.start hstep) (flush hout)

/-- Lift an original execution to the atomic presentation. -/
theorem starFromOriginal {L : Semantics.{u}} (hwb : WellBehavedTraces L)
    {s s' : L.State} {trace : Trace} (h : Star L.step s trace s') :
    Star (atomic L).step ([], s) trace ([], s') := by
  induction h with
  | refl => exact Star.refl _
  | step hs _ ih => exact (stepFromOriginal hwb hs).trans ih

/-- Original termination is preserved by the atomic presentation. -/
theorem preservesTerminates {L : Semantics.{u}} (hwb : WellBehavedTraces L)
    {trace : Trace} {result : I32} :
    Terminates L trace result → Terminates (atomic L) trace result := by
  rintro ⟨initial, final, hi, hsteps, hf⟩
  exact ⟨([], initial), ([], final), ⟨hi, rfl⟩,
    starFromOriginal hwb hsteps, ⟨hf, rfl⟩⟩

theorem terminatesIff {L : Semantics.{u}} (hwb : WellBehavedTraces L)
    {trace : Trace} {result : I32} :
    Terminates (atomic L) trace result ↔ Terminates L trace result :=
  ⟨reflectsTerminates, preservesTerminates hwb⟩

private def ValidBuffer {L : Semantics} (s : (atomic L).State) : Prop :=
  s.1 = [] ∨ OutputTrace s.1

private theorem stepValidBuffer {L : Semantics}
    (R : StronglyReceptive L) {s t s'}
    (hstep : (atomic L).step s t s') (hvalid : ValidBuffer s) :
    ValidBuffer s' := by
  cases hstep with
  | silent _ => exact .inl rfl
  | @start source ev tail target hs =>
      right
      exact R.wellBehaved source (ev :: tail) target hs
  | @emit ev tail source hout =>
      right
      intro event hmem
      exact hout event (List.mem_cons_of_mem ev hmem)

private theorem starValidBuffer {L : Semantics}
    (R : StronglyReceptive L) {s t s'}
    (h : Star (atomic L).step s t s') (hvalid : ValidBuffer s) :
    ValidBuffer s' := by
  induction h with
  | refl => exact hvalid
  | step hs _ ih => exact ih (stepValidBuffer R hs hvalid)

/-- Safety along original executions lifts to the atomic presentation. -/
theorem safeAlong {L : Semantics.{u}} (R : StronglyReceptive L)
    {source : L.State} (hsafe : L.SafeAlong source) :
    (atomic L).SafeAlong ([], source) := by
  intro trace state hreach
  intro state' hsilent
  have hall : Star (atomic L).step ([], source) trace state' := by
    simpa using hreach.trans hsilent
  have hvalid : ValidBuffer state' :=
    starValidBuffer R hall (.inl rfl)
  rcases state' with ⟨buffer, current⟩
  have horiginal := starToOriginal hall (origin := source) (pref := [])
    (Star.refl source)
  cases buffer with
  | nil =>
      have hs : L.Safe current := hsafe _ _ (by simpa using horiginal)
      rcases hs current (Star.refl current) with ⟨r, hf⟩ | ⟨t, next, hstep⟩
      · exact .inl ⟨r, hf, rfl⟩
      · cases t with
        | nil => exact .inr ⟨[], ([], next), .silent hstep⟩
        | cons ev tail => exact .inr ⟨[ev], (tail, next), .start hstep⟩
  | cons ev tail =>
      rcases hvalid with hnil | hout
      · contradiction
      · exact .inr ⟨[ev], (tail, current), .emit hout⟩

end Atomic

/-- The local CompCert forward-simulation diagram. -/
structure ForwardSimulation (L₁ : Semantics.{u}) (L₂ : Semantics.{v}) where
  Index : Type w
  order : Index → Index → Prop
  order_wf : WellFounded order
  matchState : Index → L₁.State → L₂.State → Prop
  match_initial : ∀ s₁, L₁.initialState s₁ →
    ∃ i s₂, L₂.initialState s₂ ∧ matchState i s₁ s₂
  match_final : ∀ i s₁ s₂ r,
    matchState i s₁ s₂ → L₁.finalState s₁ r → L₂.finalState s₂ r
  simulate : ∀ i s₁ t s₁' s₂,
    L₁.step s₁ t s₁' → matchState i s₁ s₂ →
    ∃ i' s₂',
      (Plus L₂.step s₂ t s₂' ∨
       (Star L₂.step s₂ t s₂' ∧ order i' i)) ∧
      matchState i' s₁' s₂'

namespace ForwardSimulation

private inductive OrderStar {I : Type u} (order : I → I → Prop) : I → I → Prop where
  | refl : OrderStar order i i
  | tail : OrderStar order i j → order j k → OrderStar order i k

private theorem OrderStar.transGenOfStep {I : Type u} {order : I → I → Prop}
    {i j k : I} (h : OrderStar order i j) (hjk : order j k) :
    Relation.TransGen order i k :=
  match h with
  | .refl => .single hjk
  | .tail h' hj => (h'.transGenOfStep hj).tail hjk

theorem simulateStar {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂) {i s₁ t s₁' s₂}
    (h : Star L₁.step s₁ t s₁') (hm : S.matchState i s₁ s₂) :
    ∃ i' s₂', Star L₂.step s₂ t s₂' ∧ S.matchState i' s₁' s₂' := by
  induction h generalizing i s₂ with
  | refl => exact ⟨i, s₂, Star.refl _, hm⟩
  | @step s₁ s₁x s₁' t₁ t₂ hs hstar ih =>
      obtain ⟨ix, s₂x, hp | ⟨hz, _⟩, hmx⟩ := S.simulate i s₁ t₁ s₁x s₂ hs hm
      · obtain ⟨i', s₂', ht, hm'⟩ := ih hmx
        exact ⟨i', s₂', hp.toStar.trans ht, hm'⟩
      · obtain ⟨i', s₂', ht, hm'⟩ := ih hmx
        exact ⟨i', s₂', hz.trans ht, hm'⟩

/-- Forward simulations preserve terminating executions, including their
trace and result. -/
theorem preservesTerminates {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂) {trace : Trace} {result : I32} :
    Terminates L₁ trace result → Terminates L₂ trace result := by
  rintro ⟨source, sourceFinal, hinit, hsteps, hfinal⟩
  obtain ⟨i, target, htinit, hm⟩ := S.match_initial source hinit
  obtain ⟨i', targetFinal, htsteps, hm'⟩ := S.simulateStar hsteps hm
  exact ⟨target, targetFinal, htinit, htsteps,
    S.match_final i' sourceFinal targetFinal result hm' hfinal⟩

private theorem simulateStarStrong {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂) {i s₁ t s₁' s₂}
    (h : Star L₁.step s₁ t s₁') (hm : S.matchState i s₁ s₂) :
    (∃ i' s₂', Plus L₂.step s₂ t s₂' ∧ S.matchState i' s₁' s₂') ∨
    (∃ i', OrderStar S.order i' i ∧ t = [] ∧
      S.matchState i' s₁' s₂) := by
  induction h generalizing i s₂ with
  | refl => exact .inr ⟨i, .refl, rfl, hm⟩
  | @step s₁ sx s₁' t₁ t₂ hs htail ih =>
      obtain ⟨ix, s₂x, hp | ⟨hz, hord⟩, hmx⟩ :=
        S.simulate i s₁ t₁ sx s₂ hs hm
      · rcases ih hmx with ⟨i', s₂', hp', hm'⟩ | ⟨i', ho', ht₂, hm'⟩
        · exact .inl ⟨i', s₂', hp.trans hp', hm'⟩
        · subst t₂
          exact .inl ⟨i', s₂x, by simpa using hp, hm'⟩
      · cases hz with
        | refl =>
          rcases ih hmx with ⟨i', s₂', hp', hm'⟩ | ⟨i', ho', ht₂, hm'⟩
          · exact .inl ⟨i', s₂', by simpa using hp', hm'⟩
          · subst t₂
            refine .inr ⟨i', ?_, by simp, hm'⟩
            cases ho' with
            | refl => exact .tail .refl hord
            | tail hab hbc => exact .tail (.tail hab hbc) hord
        | step hs₂ hrest =>
          obtain ⟨i', s₂', ht, hm'⟩ := S.simulateStar htail hmx
          exact .inl ⟨i', s₂', by
            simpa [List.append_assoc] using (Plus.left hs₂ (hrest.trans ht)), hm'⟩

theorem simulatePlus {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂) {i s₁ t s₁' s₂}
    (h : Plus L₁.step s₁ t s₁') (hm : S.matchState i s₁ s₂) :
    (∃ i' s₂', Plus L₂.step s₂ t s₂' ∧ S.matchState i' s₁' s₂') ∨
    (∃ i', Relation.TransGen S.order i' i ∧ t = [] ∧ S.matchState i' s₁' s₂) := by
  cases h with
  | left hs htail =>
      obtain ⟨ix, s₂x, hp | ⟨hz, hord⟩, hmx⟩ := S.simulate _ _ _ _ _ hs hm
      · obtain ⟨i', s₂', ht, hm'⟩ := S.simulateStar htail hmx
        exact .inl ⟨i', s₂', hp.transStar ht, hm'⟩
      · cases hz with
        | refl =>
          rcases S.simulateStarStrong htail hmx with
            ⟨i', s₂', hp', hm'⟩ | ⟨i', ho', ht, hm'⟩
          · exact .inl ⟨i', s₂', by simpa using hp', hm'⟩
          · subst ht
            refine .inr ⟨i', ?_, by simp, hm'⟩
            exact ho'.transGenOfStep hord
        | step hs₂ hrest =>
          obtain ⟨i', s₂', ht, hm'⟩ := S.simulateStar htail hmx
          exact .inl ⟨i', s₂', by
            simpa [List.append_assoc] using (Plus.left hs₂ (hrest.trans ht)), hm'⟩

/-- Build a forward simulation from the common simplified diagram where the
source state itself carries a natural-valued measure.  A target stutter is
accepted only when that measure strictly decreases. -/
def ofNatMeasure {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (measure : L₁.State → Nat)
    (matchStates : L₁.State → L₂.State → Prop)
    (matchInitial : ∀ s₁, L₁.initialState s₁ →
      ∃ s₂, L₂.initialState s₂ ∧ matchStates s₁ s₂)
    (matchFinal : ∀ s₁ s₂ r,
      matchStates s₁ s₂ → L₁.finalState s₁ r → L₂.finalState s₂ r)
    (simulation : ∀ s₁ t s₁' s₂,
      L₁.step s₁ t s₁' → matchStates s₁ s₂ →
      ∃ s₂',
        (Plus L₂.step s₂ t s₂' ∨
         (Star L₂.step s₂ t s₂' ∧ measure s₁' < measure s₁)) ∧
        matchStates s₁' s₂') :
    ForwardSimulation L₁ L₂ where
  Index := Nat
  order := Nat.lt
  order_wf := Nat.lt_wfRel.wf
  matchState i s₁ s₂ := i = measure s₁ ∧ matchStates s₁ s₂
  match_initial := by
    intro s₁ hi
    obtain ⟨s₂, hi₂, hm⟩ := matchInitial s₁ hi
    exact ⟨measure s₁, s₂, hi₂, rfl, hm⟩
  match_final := by
    intro _ s₁ s₂ r hm hf
    exact matchFinal s₁ s₂ r hm.2 hf
  simulate := by
    intro i s₁ t s₁' s₂ hs hm
    obtain ⟨rfl, hm⟩ := hm
    obtain ⟨s₂', hsteps, hm'⟩ := simulation s₁ t s₁' s₂ hs hm
    exact ⟨measure s₁', s₂', hsteps, rfl, hm'⟩

private theorem prodLex_wf {A : Type u} {B : Type v}
    {r : A → A → Prop} {s : B → B → Prop}
    (hr : WellFounded r) (hs : WellFounded s) : WellFounded (Prod.Lex r s) :=
  ⟨fun (a, b) => Prod.lexAccessible (hr.apply a) hs.apply b⟩

/-- Identity forward simulation. -/
def refl (L : Semantics.{u}) : ForwardSimulation L L where
  Index := Unit
  order := fun _ _ => False
  order_wf := ⟨fun i => .intro i (fun _ h => False.elim h)⟩
  matchState _ s₁ s₂ := s₁ = s₂
  match_initial := by
    intro s hi
    exact ⟨(), s, hi, rfl⟩
  match_final := by
    intro _ _ _ _ hm hf
    cases hm
    exact hf
  simulate := by
    intro _ s₁ t s₁' s₂ hs hm
    cases hm
    exact ⟨(), s₁', .inl (Plus.one hs), rfl⟩

/-- Composition of forward simulations, including silent stuttering on either leg. -/
def trans {L₁ : Semantics.{u}} {L₂ : Semantics.{v}} {L₃ : Semantics.{w}}
    (S₁₂ : ForwardSimulation L₁ L₂) (S₂₃ : ForwardSimulation L₂ L₃) :
    ForwardSimulation L₁ L₃ where
  Index := S₂₃.Index × S₁₂.Index
  order := Prod.Lex (Relation.TransGen S₂₃.order) S₁₂.order
  order_wf := prodLex_wf S₂₃.order_wf.transGen S₁₂.order_wf
  matchState i s₁ s₃ := ∃ s₂, S₁₂.matchState i.2 s₁ s₂ ∧ S₂₃.matchState i.1 s₂ s₃
  match_initial := by
    intro s₁ hi₁
    obtain ⟨i₁, s₂, hi₂, hm₁₂⟩ := S₁₂.match_initial s₁ hi₁
    obtain ⟨i₂, s₃, hi₃, hm₂₃⟩ := S₂₃.match_initial s₂ hi₂
    exact ⟨(i₂, i₁), s₃, hi₃, s₂, hm₁₂, hm₂₃⟩
  match_final := by
    intro i s₁ s₃ r hm hf
    rcases i with ⟨i₂, i₁⟩
    rcases hm with ⟨s₂, hm₁₂, hm₂₃⟩
    exact S₂₃.match_final i₂ s₂ s₃ r hm₂₃
      (S₁₂.match_final i₁ s₁ s₂ r hm₁₂ hf)
  simulate := by
    intro i s₁ t s₁' s₃ hs hm
    rcases i with ⟨i₂, i₁⟩
    rcases hm with ⟨s₂, hm₁₂, hm₂₃⟩
    obtain ⟨i₁', s₂', hp | ⟨hz, ho₁⟩, hm₁₂'⟩ :=
      S₁₂.simulate i₁ s₁ t s₁' s₂ hs hm₁₂
    · rcases S₂₃.simulatePlus hp hm₂₃ with
        ⟨i₂', s₃', hp₃, hm₂₃'⟩ | ⟨i₂', ho₂, rfl, hm₂₃'⟩
      · exact ⟨(i₂', i₁'), s₃', .inl hp₃, s₂', hm₁₂', hm₂₃'⟩
      · exact ⟨(i₂', i₁'), s₃, .inr ⟨Star.refl _, .left _ _ ho₂⟩,
          s₂', hm₁₂', hm₂₃'⟩
    · cases hz with
      | refl =>
          exact ⟨(i₂, i₁'), s₃, .inr ⟨Star.refl _, .right _ ho₁⟩,
            s₂, hm₁₂', hm₂₃⟩
      | step hs₂ hrest =>
          rcases S₂₃.simulatePlus (Plus.left hs₂ hrest) hm₂₃ with
            ⟨i₂', s₃', hp₃, hm₂₃'⟩ | ⟨i₂', ho₂, ht, hm₂₃'⟩
          · exact ⟨(i₂', i₁'), s₃', .inl hp₃, s₂', hm₁₂', hm₂₃'⟩
          · obtain ⟨ht₁, ht₂⟩ := List.append_eq_nil_iff.mp ht
            cases ht₁
            cases ht₂
            exact ⟨(i₂', i₁'), s₃, .inr ⟨Star.refl _, .left _ _ ho₂⟩,
              s₂', hm₁₂', hm₂₃'⟩

/-- Matching relation used to factor a forward simulation through the atomic
presentation of its source. -/
private inductive FactorMatch {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂) :
    S.Index → (atomic L₁).State → L₂.State → Prop where
  | matched {i s₁ s₂} :
      S.matchState i s₁ s₂ → FactorMatch S i ([], s₁) s₂
  | buffer {i ev tail s₁ s₂ s₂'} :
      Star L₂.step s₂ (ev :: tail) s₂' →
      S.matchState i s₁ s₂' →
      FactorMatch S i (ev :: tail, s₁) s₂

/-- Factor a forward simulation with possibly multi-event source steps through
the atomic source presentation. -/
def factorAtomic {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂) (single₂ : L₂.SingleEvents) :
    ForwardSimulation (atomic L₁) L₂ where
  Index := S.Index
  order := S.order
  order_wf := S.order_wf
  matchState := FactorMatch S
  match_initial := by
    rintro ⟨buffer, s₁⟩ ⟨hi₁, hbuffer⟩
    change buffer = [] at hbuffer
    subst buffer
    change L₁.initialState s₁ at hi₁
    obtain ⟨i, s₂, hi₂, hm⟩ := S.match_initial s₁ hi₁
    exact ⟨i, s₂, hi₂, .matched hm⟩
  match_final := by
    intro i state s₂ r hm hf
    rcases hf with ⟨hf₁, hbuffer⟩
    rcases state with ⟨buffer, s₁⟩
    change buffer = [] at hbuffer
    subst buffer
    change L₁.finalState s₁ r at hf₁
    cases hm with
    | matched hm => exact S.match_final i s₁ s₂ r hm hf₁
  simulate := by
    intro i state t state' s₂ hstep hm
    cases hstep with
    | @silent s₁ s₁' hs =>
        cases hm with
        | matched hm =>
          obtain ⟨i', s₂', hrun, hm'⟩ := S.simulate i s₁ [] s₁' s₂ hs hm
          exact ⟨i', s₂', hrun, .matched hm'⟩
    | @start s₁ ev tail s₁' hs =>
        cases hm with
        | matched hm =>
          obtain ⟨i', s₂', hrun, hm'⟩ := S.simulate i s₁ (ev :: tail) s₁' s₂ hs hm
          cases tail with
          | nil =>
              exact ⟨i', s₂', by simpa using hrun, .matched hm'⟩
          | cons ev' rest =>
              have hstar : Star L₂.step s₂ (ev :: ev' :: rest) s₂' :=
                hrun.elim Plus.toStar And.left
              obtain ⟨s₂x, hp, htail⟩ := Star.headSplit single₂ hstar
              exact ⟨i', s₂x, .inl hp, .buffer htail hm'⟩
    | @emit ev tail s₁ hout =>
        cases hm with
        | buffer hstar hm' =>
          obtain ⟨s₂x, hp, htail⟩ := Star.headSplit single₂ hstar
          cases tail with
          | nil =>
              exact ⟨i, _, .inl (hp.transStar htail), .matched hm'⟩
          | cons ev' rest =>
              exact ⟨i, s₂x, .inl hp, .buffer htail hm'⟩

end ForwardSimulation

/-- The local CompCert backward-simulation diagram. -/
structure BackwardSimulation (L₁ : Semantics.{u}) (L₂ : Semantics.{v}) where
  Index : Type w
  order : Index → Index → Prop
  order_wf : WellFounded order
  matchState : Index → L₁.State → L₂.State → Prop
  initial_exists : ∀ s₁, L₁.initialState s₁ → ∃ s₂, L₂.initialState s₂
  match_initial : ∀ s₁ s₂, L₁.initialState s₁ → L₂.initialState s₂ →
    ∃ i s₁', L₁.initialState s₁' ∧ matchState i s₁' s₂
  match_final : ∀ i s₁ s₂ r,
    matchState i s₁ s₂ → L₁.Safe s₁ → L₂.finalState s₂ r →
    ∃ s₁', Star L₁.step s₁ [] s₁' ∧ L₁.finalState s₁' r
  progress : ∀ i s₁ s₂, matchState i s₁ s₂ → L₁.Safe s₁ →
    (∃ r, L₂.finalState s₂ r) ∨ (∃ t s₂', L₂.step s₂ t s₂')
  simulate : ∀ i s₂ t s₂' s₁,
    L₂.step s₂ t s₂' → matchState i s₁ s₂ → L₁.Safe s₁ →
    ∃ i' s₁',
      (Plus L₁.step s₁ t s₁' ∨
      (Star L₁.step s₁ t s₁' ∧ order i' i)) ∧
      matchState i' s₁' s₂'

/-- The three genuinely backward diagrams still needed when a forward
simulation's own matching relation is already suitable in both directions.

The general CompCert conversion does not assume these diagrams: it derives
them by replacing `matchState` with a larger before/after relation.  Keeping
the obligations explicit here gives a small, useful conversion theorem while
making that unported realignment argument visible in the type. -/
structure ForwardToBackwardDiagrams
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂)
    (_ : Receptive L₁) (_ : Determinate L₂) : Prop where
  matchFinal : ∀ i s₁ s₂ r,
    S.matchState i s₁ s₂ → L₁.Safe s₁ → L₂.finalState s₂ r →
    ∃ s₁', Star L₁.step s₁ [] s₁' ∧ L₁.finalState s₁' r
  progress : ∀ i s₁ s₂,
    S.matchState i s₁ s₂ → L₁.Safe s₁ →
    (∃ r, L₂.finalState s₂ r) ∨ (∃ t s₂', L₂.step s₂ t s₂')
  simulate : ∀ i s₂ t s₂' s₁,
    L₂.step s₂ t s₂' → S.matchState i s₁ s₂ → L₁.Safe s₁ →
    ∃ i' s₁',
      (Plus L₁.step s₁ t s₁' ∨
       (Star L₁.step s₁ t s₁' ∧ S.order i' i)) ∧
      S.matchState i' s₁' s₂'

namespace ForwardSimulation

/-- Convert a bidirectionally usable forward matching relation into a
backward simulation.  `ForwardToBackwardDiagrams` deliberately exposes the
part that, in the full Coq proof, is discharged by the before/after trace
realignment construction. -/
def toBackwardWithDiagrams {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂)
    (R : Receptive L₁) (D : Determinate L₂)
    (B : ForwardToBackwardDiagrams S R D) : BackwardSimulation L₁ L₂ where
  Index := S.Index
  order := S.order
  order_wf := S.order_wf
  matchState := S.matchState
  initial_exists := by
    intro s₁ hi₁
    obtain ⟨_, s₂, hi₂, _⟩ := S.match_initial s₁ hi₁
    exact ⟨s₂, hi₂⟩
  match_initial := by
    intro s₁ s₂ hi₁ hi₂
    obtain ⟨i, s₂', hi₂', hm⟩ := S.match_initial s₁ hi₁
    have heq : s₂' = s₂ := D.initialUnique s₂' s₂ hi₂' hi₂
    subst s₂'
    exact ⟨i, s₁, hi₁, hm⟩
  match_final := B.matchFinal
  progress := B.progress
  simulate := B.simulate

end ForwardSimulation

namespace BackwardSimulation

private inductive OrderStar {I : Type u} (order : I → I → Prop) : I → I → Prop where
  | refl : OrderStar order i i
  | tail : OrderStar order i j → order j k → OrderStar order i k

private theorem OrderStar.transGenOfStep {I : Type u} {order : I → I → Prop}
    {i j k : I} (h : OrderStar order i j) (hjk : order j k) :
    Relation.TransGen order i k :=
  match h with
  | .refl => .single hjk
  | .tail h' hj => (h'.transGenOfStep hj).tail hjk

/-- Strong simulation of a silent target sequence. -/
private theorem simulateE0StarStrong {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : BackwardSimulation L₁ L₂) {i s₁ s₂ s₂'}
    (h : Star L₂.step s₂ [] s₂') (hm : S.matchState i s₁ s₂)
    (hsafe : L₁.Safe s₁) :
    (∃ i' s₁', Plus L₁.step s₁ [] s₁' ∧ S.matchState i' s₁' s₂') ∨
    (∃ i', OrderStar S.order i' i ∧ S.matchState i' s₁ s₂') := by
  let P := fun a b => ∀ i s₁, S.matchState i s₁ a → L₁.Safe s₁ →
    (∃ i' s₁', Plus L₁.step s₁ [] s₁' ∧ S.matchState i' s₁' b) ∨
    (∃ i', OrderStar S.order i' i ∧ S.matchState i' s₁ b)
  apply Star.e0_induction P (fun _ i s₁ hm _ => .inr ⟨i, .refl, hm⟩) ?_ h i s₁ hm hsafe
  intro a b c hab ih i s₁ hm hsafe
  obtain ⟨ix, s₁x, hp | ⟨hz, hord⟩, hmx⟩ :=
    S.simulate i a [] b s₁ hab hm hsafe
  · rcases ih ix s₁x hmx (Semantics.safe_of_star hp.toStar hsafe) with
      ⟨i', s₁', hp', hm'⟩ | ⟨i', _, hm'⟩
    · exact .inl ⟨i', s₁', hp.trans hp', hm'⟩
    · exact .inl ⟨i', s₁x, hp, hm'⟩
  · rcases Star.reflOrPlus hz with hrefl | hp₀
    · rcases hrefl with ⟨heq, _⟩
      subst s₁x
      rcases ih ix s₁ hmx hsafe with
        ⟨i', s₁', hp', hm'⟩ | ⟨i', ho', hm'⟩
      · exact .inl ⟨i', s₁', hp', hm'⟩
      · exact .inr ⟨i', .tail ho' hord, hm'⟩
    ·
      rcases ih ix s₁x hmx (Semantics.safe_of_star hp₀.toStar hsafe) with
        ⟨i', s₁', hp', hm'⟩ | ⟨i', _, hm'⟩
      · exact .inl ⟨i', s₁', hp₀.trans hp', hm'⟩
      · exact .inl ⟨i', s₁x, hp₀, hm'⟩

/-- Simulation of a silent target sequence. -/
theorem simulateE0Star {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : BackwardSimulation L₁ L₂) {i s₁ s₂ s₂'}
    (h : Star L₂.step s₂ [] s₂') (hm : S.matchState i s₁ s₂)
    (hsafe : L₁.Safe s₁) :
    ∃ i' s₁', Star L₁.step s₁ [] s₁' ∧ S.matchState i' s₁' s₂' := by
  rcases S.simulateE0StarStrong h hm hsafe with
    ⟨i', s₁', hp, hm'⟩ | ⟨i', _, hm'⟩
  · exact ⟨i', s₁', hp.toStar, hm'⟩
  · exact ⟨i', s₁, Star.refl _, hm'⟩

/-- Simulation of an arbitrary target execution by a backward simulation.
Safety is propagated along the source execution. -/
theorem simulateStar {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : BackwardSimulation L₁ L₂) {i s₁ s₂ trace s₂'}
    (h : Star L₂.step s₂ trace s₂') (hm : S.matchState i s₁ s₂)
    (hsafe : L₁.SafeAlong s₁) :
    ∃ i' s₁', Star L₁.step s₁ trace s₁' ∧
      S.matchState i' s₁' s₂' := by
  induction h generalizing i s₁ with
  | refl => exact ⟨i, s₁, Star.refl _, hm⟩
  | @step s₂ sx s₂' t₁ t₂ hs htail ih =>
      obtain ⟨ix, s₁x, hp | ⟨hz, _⟩, hmx⟩ :=
        S.simulate i s₂ t₁ sx s₁ hs hm hsafe.atStart
      · obtain ⟨i', s₁', ht, hm'⟩ :=
          ih hmx (hsafe.ofStar hp.toStar)
        exact ⟨i', s₁', hp.toStar.trans ht, hm'⟩
      · obtain ⟨i', s₁', ht, hm'⟩ :=
          ih hmx (hsafe.ofStar hz)
        exact ⟨i', s₁', hz.trans ht, hm'⟩

/-- Under the explicit hypotheses that the source has an initial state and
all states reachable from any initial state are safe, a backward simulation
reflects terminating executions of the target.  The stronger `SafeAlong`
hypothesis is necessary because local `Safe` only covers silent reachability. -/
theorem reflectsTerminates {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : BackwardSimulation L₁ L₂)
    (initialExists : ∃ source, L₁.initialState source)
    (initialSafe : ∀ source, L₁.initialState source → L₁.SafeAlong source)
    {trace : Trace} {result : I32} :
    Terminates L₂ trace result → Terminates L₁ trace result := by
  rintro ⟨target, targetFinal, htinit, htsteps, htfinal⟩
  obtain ⟨source₀, hs₀init⟩ := initialExists
  obtain ⟨i, source, hsinit, hm⟩ :=
    S.match_initial source₀ target hs₀init htinit
  have hsafe : L₁.SafeAlong source := initialSafe source hsinit
  obtain ⟨i', sourceFinal, hssteps, hm'⟩ := S.simulateStar htsteps hm hsafe
  obtain ⟨sourceFinal', hsilent, hsfinal⟩ :=
    S.match_final i' sourceFinal targetFinal result hm'
      (hsafe _ _ hssteps) htfinal
  exact ⟨source, sourceFinal', hsinit, by simpa using hssteps.trans hsilent,
    hsfinal⟩

/-- Backward simulations preserve safety from source to target. -/
theorem safe {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : BackwardSimulation L₁ L₂) {i s₁ s₂}
    (hm : S.matchState i s₁ s₂) (hsafe : L₁.Safe s₁) : L₂.Safe s₂ := by
  intro s₂' hstar
  obtain ⟨i', s₁', hs, hm'⟩ := S.simulateE0Star hstar hm hsafe
  exact S.progress i' s₁' s₂' hm' (Semantics.safe_of_star hs hsafe)

/-- A nonempty silent target execution either causes a nonempty silent source
execution, or strictly decreases the simulation index. -/
theorem simulateE0Plus {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : BackwardSimulation L₁ L₂) {i s₁ s₂ s₂'}
    (h : Plus L₂.step s₂ [] s₂') (hm : S.matchState i s₁ s₂)
    (hsafe : L₁.Safe s₁) :
    (∃ i' s₁', Plus L₁.step s₁ [] s₁' ∧ S.matchState i' s₁' s₂') ∨
    (∃ i', Relation.TransGen S.order i' i ∧ S.matchState i' s₁ s₂') := by
  obtain ⟨s₂x, hstep, htail⟩ := Plus.e0_decompose h
  obtain ⟨ix, s₁x, hp | ⟨hz, hord⟩, hmx⟩ :=
    S.simulate i s₂ [] s₂x s₁ hstep hm hsafe
  · obtain ⟨i', s₁', hrest, hm'⟩ :=
      S.simulateE0Star htail hmx (Semantics.safe_of_star hp.toStar hsafe)
    exact .inl ⟨i', s₁', hp.transStar hrest, hm'⟩
  · rcases Star.reflOrPlus hz with ⟨heq, _⟩ | hp
    · subst s₁x
      rcases S.simulateE0StarStrong htail hmx hsafe with
        ⟨i', s₁', hp', hm'⟩ | ⟨i', ho', hm'⟩
      · exact .inl ⟨i', s₁', hp', hm'⟩
      · exact .inr ⟨i', ho'.transGenOfStep hord, hm'⟩
    · obtain ⟨i', s₁', hrest, hm'⟩ :=
        S.simulateE0Star htail hmx (Semantics.safe_of_star hp.toStar hsafe)
      exact .inl ⟨i', s₁', hp.transStar hrest, hm'⟩

/-- Normalize the local backward diagram: a stuttering result that actually
took source steps is treated as a positive execution. -/
private theorem simulateStepNormalized
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : BackwardSimulation L₁ L₂) {i s₁ s₂ t s₂'}
    (h : L₂.step s₂ t s₂') (hm : S.matchState i s₁ s₂)
    (hsafe : L₁.Safe s₁) :
    (∃ i' s₁', Plus L₁.step s₁ t s₁' ∧ S.matchState i' s₁' s₂') ∨
    (∃ i', S.order i' i ∧ t = [] ∧ S.matchState i' s₁ s₂') := by
  obtain ⟨i', s₁', hp | ⟨hz, ho⟩, hm'⟩ := S.simulate i s₂ t s₂' s₁ h hm hsafe
  · exact .inl ⟨i', s₁', hp, hm'⟩
  · rcases Star.reflOrPlus hz with ⟨heq, ht⟩ | hp
    · subst s₁'
      exact .inr ⟨i', ho, ht, hm'⟩
    · exact .inl ⟨i', s₁', hp, hm'⟩

private abbrev TransIndex
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}} {L₃ : Semantics.{w}}
    (S₁₂ : BackwardSimulation L₁ L₂) (S₂₃ : BackwardSimulation L₂ L₃) :=
  S₁₂.Index × S₂₃.Index

private def TransOrder
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}} {L₃ : Semantics.{w}}
    (S₁₂ : BackwardSimulation L₁ L₂) (S₂₃ : BackwardSimulation L₂ L₃) :
    TransIndex S₁₂ S₂₃ → TransIndex S₁₂ S₂₃ → Prop :=
  Prod.Lex (Relation.TransGen S₁₂.order) S₂₃.order

/-- The middle semantics may have advanced silently between the two matching
relations.  Recording that delay is the key to compositionality. -/
private inductive TransMatch
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}} {L₃ : Semantics.{w}}
    (S₁₂ : BackwardSimulation L₁ L₂) (S₂₃ : BackwardSimulation L₂ L₃) :
    TransIndex S₁₂ S₂₃ → L₁.State → L₃.State → Prop where
  | later {i₁ i₂ s₁ s₃ s₂x s₂y} :
      S₁₂.matchState i₁ s₁ s₂x →
      Star L₂.step s₂x [] s₂y →
      S₂₃.matchState i₂ s₂y s₃ →
      TransMatch S₁₂ S₂₃ (i₁, i₂) s₁ s₃

private theorem transMatchAt
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}} {L₃ : Semantics.{w}}
    {S₁₂ : BackwardSimulation L₁ L₂} {S₂₃ : BackwardSimulation L₂ L₃}
    {i₁ i₂ s₁ s₂ s₃}
    (hm₁₂ : S₁₂.matchState i₁ s₁ s₂)
    (hm₂₃ : S₂₃.matchState i₂ s₂ s₃) :
    TransMatch S₁₂ S₂₃ (i₁, i₂) s₁ s₃ :=
  .later hm₁₂ (Star.refl _) hm₂₃

private theorem transSimulateBase
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}} {L₃ : Semantics.{w}}
    (S₁₂ : BackwardSimulation L₁ L₂) (S₂₃ : BackwardSimulation L₂ L₃)
    (single₃ : L₃.SingleEvents)
    {i₁ i₂ s₁ s₂ s₃ t s₃'}
    (hstep : L₃.step s₃ t s₃')
    (hm₁₂ : S₁₂.matchState i₁ s₁ s₂)
    (hm₂₃ : S₂₃.matchState i₂ s₂ s₃)
    (hsafe : L₁.Safe s₁) :
    ∃ i' s₁',
      (Plus L₁.step s₁ t s₁' ∨
       (Star L₁.step s₁ t s₁' ∧ TransOrder S₁₂ S₂₃ i' (i₁, i₂))) ∧
      TransMatch S₁₂ S₂₃ i' s₁' s₃' := by
  have hsafe₂ : L₂.Safe s₂ := S₁₂.safe hm₁₂ hsafe
  rcases S₂₃.simulateStepNormalized hstep hm₂₃ hsafe₂ with
    ⟨i₂', s₂', hp₂, hm₂₃'⟩ | ⟨i₂', ho₂, rfl, hm₂₃'⟩
  · have ht : t = [] ∨ t.length = 1 := by
      have hlen := single₃ _ _ _ hstep
      cases t with
      | nil => exact .inl rfl
      | cons ev rest =>
          right
          simp only [List.length_cons] at hlen ⊢
          omega
    rcases ht with rfl | ht
    · rcases S₁₂.simulateE0Plus hp₂ hm₁₂ hsafe with
        ⟨i₁', s₁', hp₁, hm₁₂'⟩ | ⟨i₁', ho₁, hm₁₂'⟩
      · exact ⟨(i₁', i₂'), s₁', .inl hp₁,
          transMatchAt hm₁₂' hm₂₃'⟩
      · exact ⟨(i₁', i₂'), s₁, .inr ⟨Star.refl _, .left _ _ ho₁⟩,
          transMatchAt hm₁₂' hm₂₃'⟩
    · obtain ⟨s₂x, s₂y, hpre, hone, hpost⟩ :=
        Star.traceOneSplit hp₂.toStar ht
      obtain ⟨i₁x, s₁x, hpre₁, hmx⟩ :=
        S₁₂.simulateE0Star hpre hm₁₂ hsafe
      have hsafex : L₁.Safe s₁x := Semantics.safe_of_star hpre₁ hsafe
      rcases S₁₂.simulateStepNormalized hone hmx hsafex with
        ⟨i₁y, s₁y, hp₁, hmy⟩ | ⟨_, _, hnil, _⟩
      · exact ⟨(i₁y, i₂'), s₁y,
          .inl (Plus.starTrans hpre₁ hp₁),
          .later hmy hpost hm₂₃'⟩
      · subst t
        simp at ht
  · exact ⟨(i₁, i₂'), s₁,
      .inr ⟨Star.refl _, .right _ ho₂⟩,
      transMatchAt hm₁₂ hm₂₃'⟩

private theorem transSimulate
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}} {L₃ : Semantics.{w}}
    (S₁₂ : BackwardSimulation L₁ L₂) (S₂₃ : BackwardSimulation L₂ L₃)
    (single₃ : L₃.SingleEvents)
    {i s₁ s₃ t s₃'}
    (hstep : L₃.step s₃ t s₃')
    (hm : TransMatch S₁₂ S₂₃ i s₁ s₃)
    (hsafe : L₁.Safe s₁) :
    ∃ i' s₁',
      (Plus L₁.step s₁ t s₁' ∨
       (Star L₁.step s₁ t s₁' ∧ TransOrder S₁₂ S₂₃ i' i)) ∧
      TransMatch S₁₂ S₂₃ i' s₁' s₃' := by
  cases hm with
  | @later i₁ i₂ _ _ s₂x s₂y hm₁₂ hmiddle hm₂₃ =>
    rcases Star.reflOrPlus hmiddle with ⟨heq, _⟩ | hplus
    · subst s₂y
      exact transSimulateBase S₁₂ S₂₃ single₃ hstep hm₁₂ hm₂₃ hsafe
    · rcases S₁₂.simulateE0Plus hplus hm₁₂ hsafe with
        ⟨i₁', s₁', hp₁, hm₁₂'⟩ | ⟨i₁', ho₁, hm₁₂'⟩
      · have hsafe' : L₁.Safe s₁' :=
          Semantics.safe_of_star hp₁.toStar hsafe
        obtain ⟨i', s₁'', hrun, hm'⟩ :=
          transSimulateBase S₁₂ S₂₃ single₃ hstep hm₁₂' hm₂₃ hsafe'
        refine ⟨i', s₁'', .inl ?_, hm'⟩
        rcases hrun with hpos | ⟨hstar, _⟩
        · simpa using hp₁.trans hpos
        · simpa using hp₁.transStar hstar
      · obtain ⟨i', s₁', hrun, hm'⟩ :=
          transSimulateBase S₁₂ S₂₃ single₃ hstep hm₁₂' hm₂₃ hsafe
        rcases hrun with hpos | ⟨hstar, horder⟩
        · exact ⟨i', s₁', .inl hpos, hm'⟩
        · refine ⟨i', s₁', .inr ⟨hstar, ?_⟩, hm'⟩
          cases horder with
          | left _ _ hfirst => exact .left _ _ (hfirst.trans ho₁)
          | right _ _ => exact .left _ _ ho₁

private theorem transOrder_wf
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}} {L₃ : Semantics.{w}}
    (S₁₂ : BackwardSimulation L₁ L₂) (S₂₃ : BackwardSimulation L₂ L₃) :
    WellFounded (TransOrder S₁₂ S₂₃) :=
  ⟨fun (i₁, i₂) =>
    Prod.lexAccessible (S₁₂.order_wf.transGen.apply i₁) S₂₃.order_wf.apply i₂⟩

/-- Composition of backward simulations.

As in CompCert, the final semantics must emit at most one event per step.  No
determinacy or receptiveness hypothesis is needed.  The composite relation
stores a silent execution in the middle semantics, which accounts for
stuttering by either component. -/
def trans {L₁ : Semantics.{u}} {L₂ : Semantics.{v}} {L₃ : Semantics.{w}}
    (S₁₂ : BackwardSimulation L₁ L₂) (S₂₃ : BackwardSimulation L₂ L₃)
    (single₃ : L₃.SingleEvents) : BackwardSimulation L₁ L₃ where
  Index := TransIndex S₁₂ S₂₃
  order := TransOrder S₁₂ S₂₃
  order_wf := transOrder_wf S₁₂ S₂₃
  matchState := TransMatch S₁₂ S₂₃
  initial_exists := by
    intro s₁ hi₁
    obtain ⟨s₂, hi₂⟩ := S₁₂.initial_exists s₁ hi₁
    exact S₂₃.initial_exists s₂ hi₂
  match_initial := by
    intro s₁ s₃ hi₁ hi₃
    obtain ⟨s₂, hi₂⟩ := S₁₂.initial_exists s₁ hi₁
    obtain ⟨i₂, s₂', hi₂', hm₂₃⟩ :=
      S₂₃.match_initial s₂ s₃ hi₂ hi₃
    obtain ⟨i₁, s₁', hi₁', hm₁₂⟩ :=
      S₁₂.match_initial s₁ s₂' hi₁ hi₂'
    exact ⟨(i₁, i₂), s₁', hi₁', transMatchAt hm₁₂ hm₂₃⟩
  match_final := by
    intro i s₁ s₃ r hm hsafe hf₃
    cases hm with
    | @later i₁ i₂ _ _ s₂x s₂y hm₁₂ hmiddle hm₂₃ =>
      have hsafe₂x : L₂.Safe s₂x := S₁₂.safe hm₁₂ hsafe
      have hsafe₂y : L₂.Safe s₂y :=
        Semantics.safe_of_star hmiddle hsafe₂x
      obtain ⟨s₂z, hfinal₂, hf₂⟩ :=
        S₂₃.match_final i₂ s₂y s₃ r hm₂₃ hsafe₂y hf₃
      obtain ⟨i₁', s₁', hmiddle₁, hm₁₂'⟩ :=
        S₁₂.simulateE0Star (hmiddle.trans hfinal₂) hm₁₂ hsafe
      obtain ⟨s₁'', hfinal₁, hf₁⟩ :=
        S₁₂.match_final i₁' s₁' s₂z r hm₁₂'
          (Semantics.safe_of_star hmiddle₁ hsafe) hf₂
      exact ⟨s₁'', hmiddle₁.trans hfinal₁, hf₁⟩
  progress := by
    intro i s₁ s₃ hm hsafe
    cases hm with
    | @later i₁ i₂ _ _ s₂x s₂y hm₁₂ hmiddle hm₂₃ =>
      have hsafe₂x : L₂.Safe s₂x := S₁₂.safe hm₁₂ hsafe
      exact S₂₃.progress i₂ s₂y s₃ hm₂₃
        (Semantics.safe_of_star hmiddle hsafe₂x)
  simulate := by
    intro i s₃ t s₃' s₁ hstep hm hsafe
    exact transSimulate S₁₂ S₂₃ single₃ hstep hm hsafe

/-- Identity backward simulation. -/
def refl (L : Semantics.{u}) : BackwardSimulation L L where
  Index := Unit
  order := fun _ _ => False
  order_wf := ⟨fun i => .intro i (fun _ h => False.elim h)⟩
  matchState _ s₁ s₂ := s₁ = s₂
  initial_exists := by
    intro s hi
    exact ⟨s, hi⟩
  match_initial := by
    intro _ s₂ _ hi₂
    exact ⟨(), s₂, hi₂, rfl⟩
  match_final := by
    intro _ s₁ s₂ r hm _ hf
    cases hm
    exact ⟨_, Star.refl _, hf⟩
  progress := by
    intro _ s₁ s₂ hm hs
    cases hm
    exact hs _ (Star.refl _)
  simulate := by
    intro _ s₂ t s₂' s₁ hs hm _
    cases hm
    exact ⟨(), s₂', .inl (Plus.one hs), rfl⟩

/-! ### Factoring a backward simulation through an atomic target

This is CompCert's `factor_backward_simulation`.  A buffered target trace is
matched by first executing that trace in the single-event source. -/

private inductive FactorAtomicMatch
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : BackwardSimulation L₁ L₂) :
    S.Index → L₁.State → (atomic L₂).State → Prop where
  | intro {i s₁ trace s₁' s₂} :
      Star L₁.step s₁ trace s₁' →
      S.matchState i s₁' s₂ →
      (trace = [] ∨ OutputTrace trace) →
      FactorAtomicMatch S i s₁ (trace, s₂)

/-- Factor a backward simulation from a single-event source through the
atomic presentation of its target.  This is the Lean counterpart of
CompCert `Smallstep.factor_backward_simulation`. -/
def factorAtomic
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : BackwardSimulation L₁ L₂)
    (single₁ : L₁.SingleEvents)
    (wellBehaved₂ : WellBehavedTraces L₂) :
    BackwardSimulation L₁ (atomic L₂) where
  Index := S.Index
  order := S.order
  order_wf := S.order_wf
  matchState := FactorAtomicMatch S
  initial_exists := by
    intro s₁ hi₁
    obtain ⟨s₂, hi₂⟩ := S.initial_exists s₁ hi₁
    exact ⟨([], s₂), hi₂, rfl⟩
  match_initial := by
    rintro s₁ ⟨buffer, s₂⟩ hi₁ ⟨hi₂, hbuffer⟩
    change buffer = [] at hbuffer
    subst buffer
    obtain ⟨i, s₁', hi₁', hm⟩ := S.match_initial s₁ s₂ hi₁ hi₂
    exact ⟨i, s₁', hi₁', .intro (Star.refl _) hm (.inl rfl)⟩
  match_final := by
    rintro i s₁ ⟨buffer, s₂⟩ r hm hsafe ⟨hf₂, hbuffer⟩
    change buffer = [] at hbuffer
    subst buffer
    cases hm with
    | intro hpre hmatch _ =>
        obtain ⟨s₁'', hsilent, hf₁⟩ :=
          S.match_final i _ s₂ r hmatch
            (Semantics.safe_of_star hpre hsafe) hf₂
        exact ⟨s₁'', hpre.trans hsilent, hf₁⟩
  progress := by
    intro i s₁ target hm hsafe
    rcases target with ⟨buffer, s₂⟩
    cases hm with
    | intro hpre hmatch hshape =>
        cases buffer with
        | nil =>
            rcases S.progress i _ s₂ hmatch
                (Semantics.safe_of_star hpre hsafe) with
              ⟨r, hf₂⟩ | ⟨trace, s₂', hstep₂⟩
            · exact .inl ⟨r, hf₂, rfl⟩
            · cases trace with
              | nil => exact .inr ⟨[], ([], s₂'), .silent hstep₂⟩
              | cons ev tail =>
                  exact .inr ⟨[ev], (tail, s₂'), .start hstep₂⟩
        | cons ev tail =>
            have hout : OutputTrace (ev :: tail) := by
              rcases hshape with hnil | hout
              · contradiction
              · exact hout
            exact .inr ⟨[ev], (tail, s₂), .emit hout⟩
  simulate := by
    intro i target trace target' s₁ hstep hm hsafe
    cases hstep with
    | @silent s₂ s₂' hstep₂ =>
        cases hm with
        | intro hpre hmatch _ =>
            obtain ⟨i', s₁'', hrun, hmatch'⟩ :=
              S.simulate i s₂ [] s₂' _ hstep₂ hmatch
                (Semantics.safe_of_star hpre hsafe)
            refine ⟨i', s₁'', ?_, .intro (Star.refl _) hmatch' (.inl rfl)⟩
            rcases hrun with hplus | ⟨hstar, horder⟩
            · exact .inl (Plus.starTrans hpre hplus)
            · exact .inr ⟨hpre.trans hstar, horder⟩
    | @start s₂ ev tail s₂' hstep₂ =>
        cases hm with
        | intro hpre hmatch _ =>
            obtain ⟨i', s₁'', hrun, hmatch'⟩ :=
              S.simulate i s₂ (ev :: tail) s₂' _ hstep₂ hmatch
                (Semantics.safe_of_star hpre hsafe)
            have hwhole : Star L₁.step s₁ (ev :: tail) s₁'' := by
              rcases hrun with hplus | ⟨hstar, _⟩
              · simpa using hpre.trans hplus.toStar
              · simpa using hpre.trans hstar
            obtain ⟨s₁x, hfirst, hrest⟩ := Star.headSplit single₁ hwhole
            have htail : tail = [] ∨ OutputTrace tail := by
              right
              exact wellBehaved₂ _ _ _ hstep₂
            exact ⟨i', s₁x, .inl hfirst,
              .intro hrest hmatch' htail⟩
    | @emit ev tail s₂ hout =>
        cases hm with
        | intro hpre hmatch _ =>
            obtain ⟨s₁x, hfirst, hrest⟩ := Star.headSplit single₁ hpre
            have htail : tail = [] ∨ OutputTrace tail := by
              right
              intro event hevent
              exact hout event (List.mem_cons_of_mem ev hevent)
            exact ⟨i, s₁x, .inl hfirst, .intro hrest hmatch htail⟩

/-- CompCert-compatible name for `factorAtomic`. -/
def factor_backward_simulation
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : BackwardSimulation L₁ L₂)
    (single₁ : L₁.SingleEvents)
    (wellBehaved₂ : WellBehavedTraces L₂) :
    BackwardSimulation L₁ (atomic L₂) :=
  S.factorAtomic single₁ wellBehaved₂

end BackwardSimulation

namespace ForwardSimulation

private inductive F2BTransition
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂) : L₁.State → L₂.State → Prop where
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

private theorem f2bProgress
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂) {i s₁ s₂}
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
            have hnext := ih i' hord hm' hsafe'
            cases hnext with
            | final hpre hf₁' hf₂ =>
                exact .final (Star.left hs₁ hpre) hf₁' hf₂
            | step hpre hs hp hmPre hmPost =>
                exact .step (Star.left hs₁ hpre) hs hp hmPre hmPost
          · exact .step (Star.refl _) hs₁ hp hm hm'

private inductive F2BIndex where
  | before (n : Nat)
  | after (n : Nat)

private inductive F2BOrder : F2BIndex → F2BIndex → Prop where
  | before {n' n} : n' < n → F2BOrder (.before n') (.before n)
  | after {n' n} : n' < n → F2BOrder (.after n') (.after n)
  | switch (n' n) : F2BOrder (.before n') (.after n)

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

private inductive F2BMatch
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂) : F2BIndex → L₁.State → L₂.State → Prop where
  | matched {i s₁ s₂} :
      S.matchState i s₁ s₂ → F2BMatch S (.after 0) s₁ s₂
  | before {n s₁ trace s₁' s₂base s₂ s₂end i i'} :
      L₁.step s₁ trace s₁' → trace ≠ [] →
      Star L₂.step s₂base [] s₂ →
      StarN L₂.step n s₂ trace s₂end →
      S.matchState i s₁ s₂base →
      S.matchState i' s₁' s₂end →
      F2BMatch S (.before n) s₁ s₂
  | after {n s₂ s₂end s₁ i} :
      StarN L₂.step (n + 1) s₂ [] s₂end →
      S.matchState i s₁ s₂end →
      F2BMatch S (.after (n + 1)) s₁ s₂

private theorem f2bMatchAfter
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    {S : ForwardSimulation L₁ L₂} {n s₂ s₂end s₁ i}
    (h : StarN L₂.step n s₂ [] s₂end)
    (hm : S.matchState i s₁ s₂end) :
    F2BMatch S (.after n) s₁ s₂ := by
  cases n with
  | zero =>
      cases h
      exact .matched hm
  | succ n =>
      exact .after h hm

theorem f2bXSimulate
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂)
    (R : Receptive L₁) (D : Determinate L₂)
    {idx s₁ s₂ t s₂'}
    (hstep₂ : L₂.step s₂ t s₂')
    (hm : F2BMatch S idx s₁ s₂) (hsafe : L₁.Safe s₁) :
    ∃ idx' s₁',
      (Plus L₁.step s₁ t s₁' ∨
       (Star L₁.step s₁ t s₁' ∧ F2BOrder idx' idx)) ∧
      F2BMatch S idx' s₁' s₂' := by
  cases hm with
  | matched hm =>
      have hprogress := f2bProgress S hm hsafe
      cases hprogress with
      | final hpre hf₁ hf₂ =>
          exact False.elim (D.finalNostep _ _ hf₂ _ _ hstep₂)
      | step hpre hstep₁ hplus hmPre hmPost =>
          cases hplus with
          | @left targetNext targetEnd firstTrace restTrace hfirst htail =>
              have htrace : firstTrace = t := D.stepTrace hfirst hstep₂
              have hstate : targetNext = s₂' :=
                (D.determ s₂ firstTrace targetNext t s₂' hfirst hstep₂).2 htrace
              subst firstTrace
              subst targetNext
              cases t with
              | nil =>
                  by_cases hrest : restTrace = []
                  · subst restTrace
                    obtain ⟨n, hn⟩ := StarN.exists_of_star htail
                    refine ⟨.after n, _, .inl ?_, f2bMatchAfter hn hmPost⟩
                    simpa using hpre.transPlus (Plus.one hstep₁)
                  · obtain ⟨n, hn⟩ := StarN.exists_of_star htail
                    refine ⟨.before n, _, .inr ⟨hpre, .switch n 0⟩, ?_⟩
                    exact .before hstep₁ (by simpa using hrest)
                      (Star.one hstep₂) hn hmPre hmPost
              | cons ev tail =>
                  have hlen := R.singleEvents _ _ _ hstep₁
                  have hrestNil : restTrace = [] := by
                    simp only [List.cons_append, List.length_cons, List.length_append] at hlen
                    exact List.eq_nil_of_length_eq_zero (by omega)
                  subst restTrace
                  obtain ⟨n, hn⟩ := StarN.exists_of_star htail
                  refine ⟨.after n, _, .inl ?_, f2bMatchAfter hn hmPost⟩
                  simpa using hpre.transPlus (Plus.one hstep₁)
  | before hstep₁ hnonempty hprefix hremaining hmBase hmEnd =>
      rename_i n sourceTrace sourcePost targetBase targetEnd iPre iPost
      cases n with
      | zero =>
          cases hremaining
          exact False.elim (hnonempty rfl)
      | succ n =>
          obtain ⟨targetNext, firstTrace, restTrace, hfirst, htail, htraceAll⟩ :=
            StarN.succ_inv hremaining
          have htrace : firstTrace = t := D.stepTrace hfirst hstep₂
          have hstate : targetNext = s₂' :=
            (D.determ s₂ firstTrace targetNext t s₂' hfirst hstep₂).2 htrace
          subst firstTrace
          subst targetNext
          cases t with
          | nil =>
              rw [htraceAll] at hstep₁ hnonempty
              refine ⟨.before n, s₁, .inr ⟨Star.refl _, .before (Nat.lt_succ_self n)⟩, ?_⟩
              exact .before hstep₁ hnonempty (hprefix.trans (Star.one hstep₂))
                htail hmBase hmEnd
          | cons ev tail =>
              have hlen := R.singleEvents _ _ _ hstep₁
              have hrestNil : restTrace = [] := by
                rw [htraceAll] at hlen
                simp only [List.cons_append, List.length_cons, List.length_append] at hlen
                exact List.eq_nil_of_length_eq_zero (by omega)
              subst restTrace
              rw [htraceAll] at hstep₁
              exact ⟨.after n, _, .inl (by simpa using (Plus.one hstep₁)),
                f2bMatchAfter htail hmEnd⟩
  | after hremaining hmEnd =>
      rename_i n targetEnd i
      obtain ⟨targetNext, firstTrace, restTrace, hfirst, htail, htraceAll⟩ :=
        StarN.succ_inv hremaining
      obtain ⟨hfirstNil, hrestNil⟩ := List.append_eq_nil_iff.mp htraceAll.symm
      subst firstTrace
      subst restTrace
      have ht : [] = t := D.stepTrace hfirst hstep₂
      have hstate : targetNext = s₂' :=
        (D.determ s₂ [] targetNext t s₂' hfirst hstep₂).2 ht
      subst t
      subst targetNext
      exact ⟨.after n, s₁,
        .inr ⟨Star.refl _, .after (Nat.lt_succ_self n)⟩,
        f2bMatchAfter htail hmEnd⟩

/-- Full forward-to-backward conversion for exact traces. -/
def toBackward
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂)
    (R : Receptive L₁) (D : Determinate L₂) :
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
            | left hfirst _ =>
                exact False.elim (D.finalNostep s₂ result hf₂ _ _ hfirst)
    | before hstep₁ hnonempty hprefix hremaining hmBase hmEnd =>
        rename_i n sourceTrace sourcePost targetBase targetEnd iPre iPost
        cases n with
        | zero =>
            cases hremaining
            exact False.elim (hnonempty rfl)
        | succ n =>
            obtain ⟨targetNext, firstTrace, restTrace, hfirst, _⟩ :=
              StarN.succ_inv hremaining
            exact False.elim (D.finalNostep s₂ result hf₂ firstTrace targetNext hfirst)
    | after hremaining hmEnd =>
        obtain ⟨targetNext, firstTrace, restTrace, hfirst, _⟩ :=
          StarN.succ_inv hremaining
        exact False.elim (D.finalNostep s₂ result hf₂ firstTrace targetNext hfirst)
  progress := by
    intro idx s₁ s₂ hm hsafe
    cases hm with
    | matched hm =>
        cases f2bProgress S hm hsafe with
        | final _ _ hf₂ => exact .inl ⟨_, hf₂⟩
        | step _ _ hplus _ _ =>
            cases hplus with
            | left hfirst _ => exact .inr ⟨_, _, hfirst⟩
    | before hstep₁ hnonempty hprefix hremaining hmBase hmEnd =>
        rename_i n sourceTrace sourcePost targetBase targetEnd iPre iPost
        cases n with
        | zero =>
            cases hremaining
            exact False.elim (hnonempty rfl)
        | succ n =>
            obtain ⟨targetNext, firstTrace, restTrace, hfirst, _⟩ :=
              StarN.succ_inv hremaining
            exact .inr ⟨firstTrace, targetNext, hfirst⟩
    | after hremaining hmEnd =>
        obtain ⟨targetNext, firstTrace, restTrace, hfirst, _⟩ :=
          StarN.succ_inv hremaining
        exact .inr ⟨firstTrace, targetNext, hfirst⟩
  simulate := by
    intro idx s₂ t s₂' s₁ hstep hm hsafe
    exact f2bXSimulate S R D hstep hm hsafe

/-- Complete conversion for a possibly multi-event, strongly receptive source.
The resulting backward simulation starts at the atomic presentation; finite
executions collapse back to the original semantics via `Atomic.reflectsTerminates`. -/
def toBackwardStrong
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂)
    (R : StronglyReceptive L₁) (D : Determinate L₂) :
    BackwardSimulation (atomic L₁) L₂ :=
  toBackward (S.factorAtomic D.singleEvents) (Atomic.receptive L₁ R) D

theorem reflectsTerminatesStrong
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂)
    (R : StronglyReceptive L₁) (D : Determinate L₂)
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
    exact Atomic.safeAlong R (initialSafe source hi)
  exact Atomic.reflectsTerminates
    ((toBackwardStrong S R D).reflectsTerminates hatomicInit hatomicSafe hterm)

/-- Conditional finite-execution reflection through `toBackward`.

This is the immediately usable semantic payoff of the partial
forward-to-backward port.  All assumptions beyond CompCert's standard
receptiveness/determinacy hypotheses are isolated in
`ForwardToBackwardDiagrams`; no converse behavior theorem is hidden in this
statement. -/
theorem reflectsTerminatesOfBackwardDiagrams
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂)
    (R : Receptive L₁) (D : Determinate L₂)
    (B : ForwardToBackwardDiagrams S R D)
    (initialExists : ∃ source, L₁.initialState source)
    (initialSafe : ∀ source, L₁.initialState source → L₁.SafeAlong source)
    {trace : Trace} {result : I32} :
    Terminates L₂ trace result → Terminates L₁ trace result :=
  (S.toBackwardWithDiagrams R D B).reflectsTerminates initialExists initialSafe

/-- Reflection pipeline for a forward simulation whose source can emit
several events per step: factor through `atomic`, use the explicit backward
diagrams there, then collapse the atomic execution back to the original
semantics. -/
theorem reflectsTerminatesStrongOfBackwardDiagrams
    {L₁ : Semantics.{u}} {L₂ : Semantics.{v}}
    (S : ForwardSimulation L₁ L₂)
    (R : StronglyReceptive L₁) (D : Determinate L₂)
    (B : ForwardToBackwardDiagrams
      (S.factorAtomic D.singleEvents) (Atomic.receptive L₁ R) D)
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
    exact Atomic.safeAlong R (initialSafe source hi)
  apply Atomic.reflectsTerminates
  exact (S.factorAtomic D.singleEvents).reflectsTerminatesOfBackwardDiagrams
    (Atomic.receptive L₁ R) D B hatomicInit hatomicSafe hterm

end ForwardSimulation

end Smallstep
end CompCert
