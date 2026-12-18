/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Events.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Events.v`, verbatim:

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
import CompCert.Common.EventsRel
import CompCert.Common.SenvProof

/-!
# Trace matching, receptiveness and determinacy of external calls

This module ports the part of CompCert's `Events.v` that the
forward-to-backward simulation theorem relies on:

* `eventval_valid`, `eventval_type` and `match_traces` (`EventvalValid`,
  `Eventval.type`, `MatchTraces`);
* the properties `ec_receptive` and `ec_determ` of `extcall_properties`
  (`ExtcallReceptive`, `ExtcallDeterm`);
* their proofs for every builtin (volatile loads and stores, `malloc`,
  `free`, `memcpy`, annotations, debug, known builtins), and the
  corresponding hypothesis on the two opaque semantics of an `ExtSpec`
  (`ExtSpec.ReceptiveDeterminate`), as in CompCert where
  `external_functions_sem` and `inline_assembly_sem` are axiomatised with
  their `extcall_properties`;
* `external_call_receptive` and `external_call_determ`
  (`externalCall_receptive`, `externalCall_determ`).

Coq's `Senv.t` carries its well-formedness proofs (`find_symbol_injective`,
`public_symbol_exists`, ...); this port keeps them in the separate predicate
`Senv.Wf`, so the statements below take `Senv.Wf ge` where CompCert relies on
those fields.

`ExternalCallDeterminate` (`Cfrontend/ClightDeterminacy.lean`), the
exact-trace determinacy formerly assumed by the backward theorems, is
unsatisfiable (`externalCallDeterminate_false`).  The hypothesis used now,
`ExtSpec.ReceptiveDeterminate`, is satisfiable
(`Common/EventsDeterminacyWitness.lean`).
-/

namespace CompCert

/-! ## Trace matching -/

/-- CompCert's `eventval_type`. -/
def Eventval.type : Eventval → Typ
  | .EVint _ => .Tint
  | .EVlong _ => .Tlong
  | .EVfloat _ => .Tfloat
  | .EVsingle _ => .Tsingle
  | .EVptr_global _ _ => Typ.Tptr

/-- CompCert's `eventval_valid`. -/
def EventvalValid (ge : Senv) : Eventval → Prop
  | .EVptr_global id _ => ge.publicSymbol id = true
  | _ => True

/-- CompCert's `match_traces`: matching between the traces of two transitions
from the same state.  Arguments (provided by the program) must be equal;
results (provided by the outside world) may differ, as long as they are valid
and of the same type. -/
inductive MatchTraces (ge : Senv) : Trace → Trace → Prop where
  | nil : MatchTraces ge [] []
  | syscall (id : String) (args : List Eventval) (res₁ res₂ : Eventval) :
      EventvalValid ge res₁ → EventvalValid ge res₂ → res₁.type = res₂.type →
      MatchTraces ge [.Event_syscall id args res₁] [.Event_syscall id args res₂]
  | vload (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (res₁ res₂ : Eventval) :
      EventvalValid ge res₁ → EventvalValid ge res₂ → res₁.type = res₂.type →
      MatchTraces ge [.Event_vload chunk id ofs res₁] [.Event_vload chunk id ofs res₂]
  | vstore (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (arg : Eventval) :
      MatchTraces ge [.Event_vstore chunk id ofs arg] [.Event_vstore chunk id ofs arg]
  | annot (id : String) (args : List Eventval) :
      MatchTraces ge [.Event_annot id args] [.Event_annot id args]

namespace MatchTraces

variable {ge : Senv}

/-- CompCert's `match_traces_preserved`. -/
theorem preserved {ge₁ ge₂ : Senv}
    (hpub : ∀ id, ge₂.publicSymbol id = ge₁.publicSymbol id)
    {t₁ t₂ : Trace} (h : MatchTraces ge₁ t₁ t₂) : MatchTraces ge₂ t₁ t₂ := by
  have hvalid : ∀ ev, EventvalValid ge₁ ev → EventvalValid ge₂ ev := by
    intro ev hv
    cases ev <;> simp_all [EventvalValid]
  cases h with
  | nil => exact .nil
  | syscall _ _ _ _ h₁ h₂ ht => exact .syscall _ _ _ _ (hvalid _ h₁) (hvalid _ h₂) ht
  | vload _ _ _ _ _ h₁ h₂ ht => exact .vload _ _ _ _ _ (hvalid _ h₁) (hvalid _ h₂) ht
  | vstore => exact .vstore _ _ _ _
  | annot => exact .annot _ _

theorem length_le {t₁ t₂ : Trace} (h : MatchTraces ge t₁ t₂) : t₁.length ≤ 1 := by
  cases h <;> simp

theorem length_eq {t₁ t₂ : Trace} (h : MatchTraces ge t₁ t₂) : t₁.length = t₂.length := by
  cases h <;> simp

theorem nil_left {t : Trace} (h : MatchTraces ge [] t) : t = [] := by
  cases h; rfl

theorem nil_right {t : Trace} (h : MatchTraces ge t []) : t = [] := by
  cases h; rfl

theorem vstore_left {chunk id ofs arg t}
    (h : MatchTraces ge [.Event_vstore chunk id ofs arg] t) :
    t = [.Event_vstore chunk id ofs arg] := by
  cases h; rfl

theorem annot_left {id args t} (h : MatchTraces ge [.Event_annot id args] t) :
    t = [.Event_annot id args] := by
  cases h; rfl

/-- Single-event matching never relates a trace to the empty trace unless
both are empty. -/
theorem nil_iff {t₁ t₂ : Trace} (h : MatchTraces ge t₁ t₂) : t₁ = [] ↔ t₂ = [] := by
  cases h <;> simp

end MatchTraces

/-! ## Event values -/

section Eventval

variable {ge : Senv}

/-- CompCert's `eventval_match_valid`. -/
theorem eventvalMatch_valid {ev : Eventval} {ty : Typ} {v : Val}
    (h : EventvalMatch ge ev ty v) : EventvalValid ge ev := by
  cases h <;> simp_all [EventvalValid]

/-- CompCert's `eventval_match_same_type`. -/
theorem eventvalMatch_sameType {ev₁ ev₂ : Eventval} {ty : Typ} {v₁ v₂ : Val}
    (h₁ : EventvalMatch ge ev₁ ty v₁) (h₂ : EventvalMatch ge ev₂ ty v₂) :
    ev₁.type = ev₂.type := by
  cases h₁ <;> cases h₂ <;> first | rfl | simp_all [Eventval.type, Typ.Tptr, Archi.ptr64]

/-- CompCert's `eventval_match_determ_1`. -/
theorem eventvalMatch_determ₁ {ev : Eventval} {ty : Typ} {v₁ v₂ : Val}
    (h₁ : EventvalMatch ge ev ty v₁) (h₂ : EventvalMatch ge ev ty v₂) : v₁ = v₂ := by
  cases h₁ with
  | ev_match_ptr id b ofs _ hf =>
      cases h₂ with
      | ev_match_ptr _ b₂ _ _ hf₂ =>
          rw [hf] at hf₂
          cases hf₂
          rfl
  | _ => cases h₂ <;> rfl

/-- CompCert's `eventval_match_determ_2` (uses `find_symbol_injective`). -/
theorem eventvalMatch_determ₂ (hwf : Senv.Wf ge) {ev₁ ev₂ : Eventval} {ty : Typ} {v : Val}
    (h₁ : EventvalMatch ge ev₁ ty v) (h₂ : EventvalMatch ge ev₂ ty v) : ev₁ = ev₂ := by
  cases h₁ with
  | ev_match_int => cases h₂; rfl
  | ev_match_long => cases h₂; rfl
  | ev_match_float => cases h₂; rfl
  | ev_match_single => cases h₂; rfl
  | ev_match_ptr id b ofs _ hf =>
      cases h₂ with
      | ev_match_ptr id₂ _ _ _ hf₂ => rw [hwf.findSymbolInjective id id₂ b hf hf₂]

/-- CompCert's `eventval_list_match_determ_2`. -/
theorem eventvalListMatch_determ₂ (hwf : Senv.Wf ge)
    {evs₁ evs₂ : List Eventval} {tys : List Typ} {vs : List Val}
    (h₁ : EventvalListMatch ge evs₁ tys vs) (h₂ : EventvalListMatch ge evs₂ tys vs) :
    evs₁ = evs₂ := by
  induction h₁ generalizing evs₂ with
  | evl_match_nil => cases h₂; rfl
  | evl_match_cons _ _ _ _ _ _ he _ ih =>
      cases h₂ with
      | evl_match_cons _ _ _ _ _ _ he₂ hl₂ =>
          rw [eventvalMatch_determ₂ hwf he he₂, ih hl₂]

/-- CompCert's `eventval_match_receptive` (uses `public_symbol_exists`). -/
theorem eventvalMatch_receptive (hwf : Senv.Wf ge) {ev₁ ev₂ : Eventval} {ty : Typ} {v₁ : Val}
    (h : EventvalMatch ge ev₁ ty v₁) (hv₂ : EventvalValid ge ev₂)
    (ht : ev₁.type = ev₂.type) : ∃ v₂, EventvalMatch ge ev₂ ty v₂ := by
  have hptr : ∀ id ofs, ge.publicSymbol id = true →
      ∃ v₂, EventvalMatch ge (.EVptr_global id ofs) Typ.Tptr v₂ := by
    intro id ofs hpub
    obtain ⟨b, hb⟩ := hwf.publicSymbolExists id hpub
    exact ⟨.Vptr b ofs, .ev_match_ptr id b ofs hpub hb⟩
  cases h with
  | ev_match_int =>
      cases ev₂ with
      | EVint n => exact ⟨_, .ev_match_int n⟩
      | _ => simp [Eventval.type, Typ.Tptr, Archi.ptr64] at ht
  | ev_match_long =>
      cases ev₂ with
      | EVlong n => exact ⟨_, .ev_match_long n⟩
      | EVptr_global id ofs =>
          have := hptr id ofs hv₂
          simpa [Typ.Tptr, Archi.ptr64] using this
      | _ => simp [Eventval.type] at ht
  | ev_match_float =>
      cases ev₂ with
      | EVfloat f => exact ⟨_, .ev_match_float f⟩
      | _ => simp [Eventval.type, Typ.Tptr, Archi.ptr64] at ht
  | ev_match_single =>
      cases ev₂ with
      | EVsingle f => exact ⟨_, .ev_match_single f⟩
      | _ => simp [Eventval.type, Typ.Tptr, Archi.ptr64] at ht
  | ev_match_ptr =>
      cases ev₂ with
      | EVptr_global id ofs => exact hptr id ofs hv₂
      | EVlong n =>
          have : EventvalMatch ge (.EVlong n) .Tlong (.Vlong n) := .ev_match_long n
          exact ⟨_, by simpa [Typ.Tptr, Archi.ptr64] using this⟩
      | _ => simp [Eventval.type, Typ.Tptr, Archi.ptr64] at ht

end Eventval

/-! ## `ec_receptive` and `ec_determ` -/

/-- CompCert's `ec_receptive`, at well-formed symbol environments. -/
def ExtcallReceptive (sem : ExtcallSem) : Prop :=
  ∀ ge vargs m t₁ vres₁ m₁ t₂, Senv.Wf ge →
    sem ge vargs m t₁ vres₁ m₁ → MatchTraces ge t₁ t₂ →
    ∃ vres₂ m₂, sem ge vargs m t₂ vres₂ m₂

/-- CompCert's `ec_determ`, at well-formed symbol environments. -/
def ExtcallDeterm (sem : ExtcallSem) : Prop :=
  ∀ ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂, Senv.Wf ge →
    sem ge vargs m t₁ vres₁ m₁ → sem ge vargs m t₂ vres₂ m₂ →
    MatchTraces ge t₁ t₂ ∧ (t₁ = t₂ → vres₁ = vres₂ ∧ m₁ = m₂)

namespace ExtSpec

/-- The `ec_receptive` and `ec_determ` fields of CompCert's
`external_functions_properties` and `inline_assembly_properties`: the two
opaque semantics of `S` are receptive and determinate up to `MatchTraces`.
Together with `S.SingleEvents` (`ec_trace_length`) this is what the
forward-to-backward simulation theorem needs from `S`. -/
structure ReceptiveDeterminate (S : ExtSpec) : Prop where
  externalFunctionsReceptive : ∀ name sg, ExtcallReceptive (S.externalFunctionsSem name sg)
  inlineAssemblyReceptive : ∀ text sg, ExtcallReceptive (S.inlineAssemblySem text sg)
  externalFunctionsDeterm : ∀ name sg, ExtcallDeterm (S.externalFunctionsSem name sg)
  inlineAssemblyDeterm : ∀ text sg, ExtcallDeterm (S.inlineAssemblySem text sg)

end ExtSpec

/-! ## Builtins -/

section Builtins

/-- A semantics that emits only traces matching themselves and is
exact-trace determinate satisfies `ec_determ`. -/
private theorem extcallDeterm_of_exact {sem : ExtcallSem}
    (hrefl : ∀ ge vargs m t vres m', Senv.Wf ge → sem ge vargs m t vres m' → MatchTraces ge t t)
    (hexact : ∀ ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂, Senv.Wf ge →
      sem ge vargs m t₁ vres₁ m₁ → sem ge vargs m t₂ vres₂ m₂ →
      t₁ = t₂ ∧ vres₁ = vres₂ ∧ m₁ = m₂) :
    ExtcallDeterm sem := by
  intro ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ hwf h₁ h₂
  obtain ⟨ht, hv, hm⟩ := hexact ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ hwf h₁ h₂
  subst ht
  exact ⟨hrefl ge vargs m t₁ vres₁ m₁ hwf h₁, fun _ => ⟨hv, hm⟩⟩

/-- A semantics whose traces match only themselves is receptive. -/
private theorem extcallReceptive_of_rigid {sem : ExtcallSem}
    (hrigid : ∀ ge vargs m t₁ vres m' t₂, sem ge vargs m t₁ vres m' →
      MatchTraces ge t₁ t₂ → t₂ = t₁) :
    ExtcallReceptive sem := by
  intro ge vargs m t₁ vres₁ m₁ t₂ _ h hm
  rw [hrigid ge vargs m t₁ vres₁ m₁ t₂ h hm]
  exact ⟨vres₁, m₁, h⟩

private theorem silent_rigid {ge : Senv} {t₂ : Trace} (h : MatchTraces ge E0 t₂) : t₂ = E0 :=
  MatchTraces.nil_left h

private theorem vptrofs_inj {a b : Ptrofs} (h : Val.Vptrofs a = Val.Vptrofs b) : a = b := by
  unfold Val.Vptrofs at h
  simp only [Archi.ptr64, if_true, Val.Vlong.injEq, Ptrofs.toInt64, Ptrofs.unsigned,
    Wrd.unsigned, Wrd.repr] at h
  simpa using h

/-- CompCert's `volatile_load_receptive`. -/
theorem volatileLoad_receptive {ge : Senv} (hwf : Senv.Wf ge) {chunk : MemoryChunk} {m : Mem}
    {b : Block} {ofs : Ptrofs} {t₁ t₂ : Trace} {v₁ : Val}
    (h : VolatileLoad ge chunk m b ofs t₁ v₁) (hm : MatchTraces ge t₁ t₂) :
    ∃ v₂, VolatileLoad ge chunk m b ofs t₂ v₂ := by
  cases h with
  | volatile_load_vol id ev v hvol hfind hev =>
      cases hm with
      | vload _ _ _ _ res₂ _ hv₂ ht =>
          obtain ⟨v₂, hev₂⟩ := eventvalMatch_receptive hwf hev hv₂ ht
          exact ⟨_, .volatile_load_vol _ _ _ _ id _ _ hvol hfind hev₂⟩
  | volatile_load_nonvol v hvol hload =>
      rw [silent_rigid hm]
      exact ⟨_, .volatile_load_nonvol _ _ _ _ _ hvol hload⟩

/-- CompCert's `volatile_store_receptive`. -/
theorem volatileStore_receptive {ge : Senv} {chunk : MemoryChunk} {m : Mem}
    {b : Block} {ofs : Ptrofs} {v : Val} {t₁ t₂ : Trace} {m' : Mem}
    (h : VolatileStore ge chunk m b ofs v t₁ m') (hm : MatchTraces ge t₁ t₂) : t₂ = t₁ := by
  cases h with
  | volatile_store_vol => exact MatchTraces.vstore_left hm
  | volatile_store_nonvol => exact silent_rigid hm

theorem volatileLoadSem_receptive (chunk : MemoryChunk) :
    ExtcallReceptive (VolatileLoadSem chunk) := by
  intro ge vargs m t₁ vres₁ m₁ t₂ hwf h hm
  cases h with
  | volatile_load_sem_intro b ofs _ _ _ hl =>
      cases hl with
      | volatile_load_vol id ev v hvol hfind hev =>
          cases hm with
          | vload _ _ _ _ res₂ _ hv₂ ht =>
              obtain ⟨v₂, hev₂⟩ := eventvalMatch_receptive hwf hev hv₂ ht
              exact ⟨_, _, .volatile_load_sem_intro _ _ _ _ _
                (.volatile_load_vol _ _ _ _ id _ _ hvol hfind hev₂)⟩
      | volatile_load_nonvol v hvol hload =>
          rw [silent_rigid hm]
          exact ⟨_, _, .volatile_load_sem_intro _ _ _ _ _
            (.volatile_load_nonvol _ _ _ _ _ hvol hload)⟩

theorem volatileLoadSem_determ (chunk : MemoryChunk) :
    ExtcallDeterm (VolatileLoadSem chunk) := by
  intro ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ hwf h₁ h₂
  cases h₁ with
  | volatile_load_sem_intro b ofs _ _ _ hl₁ =>
      cases h₂ with
      | volatile_load_sem_intro _ _ _ _ _ hl₂ =>
          cases hl₁ with
          | volatile_load_vol id₁ ev₁ v₁ hvol₁ hfind₁ hev₁ =>
              cases hl₂ with
              | volatile_load_vol id₂ ev₂ v₂ _ hfind₂ hev₂ =>
                  have hid := hwf.findSymbolInjective id₁ id₂ b hfind₁ hfind₂
                  subst hid
                  refine ⟨.vload _ _ _ _ _ (eventvalMatch_valid hev₁)
                    (eventvalMatch_valid hev₂) (eventvalMatch_sameType hev₁ hev₂), ?_⟩
                  intro ht
                  simp only [List.cons.injEq, Event.Event_vload.injEq, and_true,
                    true_and] at ht
                  subst ht
                  rw [eventvalMatch_determ₁ hev₁ hev₂]
                  exact ⟨rfl, rfl⟩
              | volatile_load_nonvol _ hvol₂ _ =>
                  rw [hvol₁] at hvol₂; cases hvol₂
          | volatile_load_nonvol _ hvol₁ hload₁ =>
              cases hl₂ with
              | volatile_load_vol _ _ _ hvol₂ _ _ =>
                  rw [hvol₁] at hvol₂; cases hvol₂
              | volatile_load_nonvol _ _ hload₂ =>
                  rw [hload₁] at hload₂
                  cases hload₂
                  exact ⟨.nil, fun _ => ⟨rfl, rfl⟩⟩

theorem volatileStoreSem_receptive (chunk : MemoryChunk) :
    ExtcallReceptive (VolatileStoreSem chunk) := by
  apply extcallReceptive_of_rigid
  intro ge vargs m t₁ vres m' t₂ h hm
  cases h with
  | volatile_store_sem_intro _ _ _ _ _ _ hs =>
      cases hs with
      | volatile_store_vol => exact MatchTraces.vstore_left hm
      | volatile_store_nonvol => exact silent_rigid hm

theorem volatileStoreSem_determ (chunk : MemoryChunk) :
    ExtcallDeterm (VolatileStoreSem chunk) := by
  apply extcallDeterm_of_exact
  · intro ge vargs m t vres m' _ h
    cases h with
    | volatile_store_sem_intro _ _ _ _ _ _ hs =>
        cases hs with
        | volatile_store_vol => exact .vstore _ _ _ _
        | volatile_store_nonvol => exact .nil
  · intro ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ hwf h₁ h₂
    cases h₁ with
    | volatile_store_sem_intro b ofs _ v _ _ hs₁ =>
        cases h₂ with
        | volatile_store_sem_intro _ _ _ _ _ _ hs₂ =>
            cases hs₁ with
            | volatile_store_vol id₁ ev₁ _ hvol₁ hfind₁ hev₁ =>
                cases hs₂ with
                | volatile_store_vol id₂ ev₂ _ _ hfind₂ hev₂ =>
                    have hid := hwf.findSymbolInjective id₁ id₂ b hfind₁ hfind₂
                    subst hid
                    rw [eventvalMatch_determ₂ hwf hev₁ hev₂]
                    exact ⟨rfl, rfl, rfl⟩
                | volatile_store_nonvol _ _ hvol₂ _ =>
                    rw [hvol₁] at hvol₂; cases hvol₂
            | volatile_store_nonvol _ _ hvol₁ hm₁ =>
                cases hs₂ with
                | volatile_store_vol _ _ _ hvol₂ _ _ =>
                    rw [hvol₁] at hvol₂; cases hvol₂
                | volatile_store_nonvol _ _ _ hm₂ =>
                    rw [hm₁] at hm₂
                    cases hm₂
                    exact ⟨rfl, rfl, rfl⟩

theorem extcallMallocSem_receptive : ExtcallReceptive ExtcallMallocSem := by
  apply extcallReceptive_of_rigid
  intro ge vargs m t₁ vres m' t₂ h hm
  cases h
  exact silent_rigid hm

theorem extcallMallocSem_determ : ExtcallDeterm ExtcallMallocSem := by
  apply extcallDeterm_of_exact
  · intro ge vargs m t vres m' _ h
    cases h
    exact .nil
  · intro ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ _ h₁ h₂
    cases h₁ with
    | extcall_malloc_sem_intro sz _ ma b _ ha hs =>
        generalize hva : [Val.Vptrofs sz] = va at h₂
        cases h₂ with
        | extcall_malloc_sem_intro sz₂ _ ma₂ b₂ _ ha₂ hs₂ =>
            have hsz := vptrofs_inj (List.cons.inj hva).1
            subst hsz
            rw [ha] at ha₂
            cases ha₂
            rw [hs] at hs₂
            cases hs₂
            exact ⟨rfl, rfl, rfl⟩

theorem extcallFreeSem_receptive : ExtcallReceptive ExtcallFreeSem := by
  apply extcallReceptive_of_rigid
  intro ge vargs m t₁ vres m' t₂ h hm
  cases h <;> exact silent_rigid hm

theorem extcallFreeSem_determ : ExtcallDeterm ExtcallFreeSem := by
  apply extcallDeterm_of_exact
  · intro ge vargs m t vres m' _ h
    cases h <;> exact .nil
  · intro ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ _ h₁ h₂
    cases h₁ with
    | extcall_free_sem_ptr b lo sz _ _ hl hf =>
        cases h₂ with
        | extcall_free_sem_ptr _ _ sz₂ _ _ hl₂ hf₂ =>
            rw [hl] at hl₂
            have hsz := vptrofs_inj (Option.some.inj hl₂)
            subst hsz
            rw [hf] at hf₂
            cases hf₂
            exact ⟨rfl, rfl, rfl⟩
    | extcall_free_sem_null _ =>
        cases h₂ with
        | extcall_free_sem_null _ => exact ⟨rfl, rfl, rfl⟩

theorem extcallMemcpySem_receptive (sz al : Int) : ExtcallReceptive (ExtcallMemcpySem sz al) := by
  apply extcallReceptive_of_rigid
  intro ge vargs m t₁ vres m' t₂ h hm
  cases h
  exact silent_rigid hm

theorem extcallMemcpySem_determ (sz al : Int) : ExtcallDeterm (ExtcallMemcpySem sz al) := by
  apply extcallDeterm_of_exact
  · intro ge vargs m t vres m' _ h
    cases h
    exact .nil
  · intro ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ _ h₁ h₂
    cases h₁ with
    | extcall_memcpy_sem_intro _ _ _ _ _ _ _ _ _ _ _ _ _ hl hs =>
        cases h₂ with
        | extcall_memcpy_sem_intro _ _ _ _ _ _ _ _ _ _ _ _ _ hl₂ hs₂ =>
            rw [hl] at hl₂
            cases hl₂
            rw [hs] at hs₂
            cases hs₂
            exact ⟨rfl, rfl, rfl⟩

theorem extcallAnnotSem_receptive (text : String) (tys : List Typ) :
    ExtcallReceptive (ExtcallAnnotSem text tys) := by
  apply extcallReceptive_of_rigid
  intro ge vargs m t₁ vres m' t₂ h hm
  cases h
  exact MatchTraces.annot_left hm

theorem extcallAnnotSem_determ (text : String) (tys : List Typ) :
    ExtcallDeterm (ExtcallAnnotSem text tys) := by
  apply extcallDeterm_of_exact
  · intro ge vargs m t vres m' _ h
    cases h
    exact .annot _ _
  · intro ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ hwf h₁ h₂
    cases h₁ with
    | extcall_annot_sem_intro _ he₁ =>
        cases h₂ with
        | extcall_annot_sem_intro _ he₂ =>
            rw [eventvalListMatch_determ₂ hwf he₁ he₂]
            exact ⟨rfl, rfl, rfl⟩

theorem extcallAnnotValSem_receptive (text : String) (ty : Typ) :
    ExtcallReceptive (ExtcallAnnotValSem text ty) := by
  apply extcallReceptive_of_rigid
  intro ge vargs m t₁ vres m' t₂ h hm
  cases h
  exact MatchTraces.annot_left hm

theorem extcallAnnotValSem_determ (text : String) (ty : Typ) :
    ExtcallDeterm (ExtcallAnnotValSem text ty) := by
  apply extcallDeterm_of_exact
  · intro ge vargs m t vres m' _ h
    cases h
    exact .annot _ _
  · intro ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ hwf h₁ h₂
    cases h₁ with
    | extcall_annot_val_sem_intro _ _ _ he₁ =>
        cases h₂ with
        | extcall_annot_val_sem_intro _ _ _ he₂ =>
            rw [eventvalMatch_determ₂ hwf he₁ he₂]
            exact ⟨rfl, rfl, rfl⟩

theorem extcallDebugSem_receptive : ExtcallReceptive ExtcallDebugSem := by
  apply extcallReceptive_of_rigid
  intro ge vargs m t₁ vres m' t₂ h hm
  cases h
  exact silent_rigid hm

theorem extcallDebugSem_determ : ExtcallDeterm ExtcallDebugSem := by
  apply extcallDeterm_of_exact
  · intro ge vargs m t vres m' _ h
    cases h
    exact .nil
  · intro ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ _ h₁ h₂
    cases h₁
    cases h₂
    exact ⟨rfl, rfl, rfl⟩

theorem knownBuiltinSem_receptive (bf : StandardBuiltin) :
    ExtcallReceptive (KnownBuiltinSem bf) := by
  apply extcallReceptive_of_rigid
  intro ge vargs m t₁ vres m' t₂ h hm
  cases h
  exact silent_rigid hm

theorem knownBuiltinSem_determ (bf : StandardBuiltin) :
    ExtcallDeterm (KnownBuiltinSem bf) := by
  apply extcallDeterm_of_exact
  · intro ge vargs m t vres m' _ h
    cases h
    exact .nil
  · intro ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ _ h₁ h₂
    cases h₁ with
    | known_builtin_sem_intro _ _ hs₁ =>
        cases h₂ with
        | known_builtin_sem_intro _ _ hs₂ =>
            rw [hs₁] at hs₂
            cases hs₂
            exact ⟨rfl, rfl, rfl⟩

end Builtins

/-! ## `external_call_receptive` and `external_call_determ` -/

theorem builtinOrExternalSem_receptive {S : ExtSpec} (hS : S.ReceptiveDeterminate)
    (name : String) (sg : Signature) : ExtcallReceptive (builtinOrExternalSem S name sg) := by
  unfold builtinOrExternalSem
  split
  · exact knownBuiltinSem_receptive _
  · exact hS.externalFunctionsReceptive name sg

theorem builtinOrExternalSem_determ {S : ExtSpec} (hS : S.ReceptiveDeterminate)
    (name : String) (sg : Signature) : ExtcallDeterm (builtinOrExternalSem S name sg) := by
  unfold builtinOrExternalSem
  split
  · exact knownBuiltinSem_determ _
  · exact hS.externalFunctionsDeterm name sg

/-- CompCert's `external_call_receptive`. -/
theorem externalCall_receptive {S : ExtSpec} (hS : S.ReceptiveDeterminate)
    (ef : ExternalFunction) : ExtcallReceptive (externalCall S ef) := by
  cases ef with
  | EF_external name sg => exact hS.externalFunctionsReceptive name sg
  | EF_builtin name sg | EF_runtime name sg => exact builtinOrExternalSem_receptive hS name sg
  | EF_vload chunk => exact volatileLoadSem_receptive chunk
  | EF_vstore chunk => exact volatileStoreSem_receptive chunk
  | EF_malloc => exact extcallMallocSem_receptive
  | EF_free => exact extcallFreeSem_receptive
  | EF_memcpy sz al => exact extcallMemcpySem_receptive sz al
  | EF_annot _ text tys => exact extcallAnnotSem_receptive text tys
  | EF_annot_val _ text ty => exact extcallAnnotValSem_receptive text ty
  | EF_inline_asm text sg _ => exact hS.inlineAssemblyReceptive text sg
  | EF_debug => exact extcallDebugSem_receptive

/-- CompCert's `external_call_determ`. -/
theorem externalCall_determ {S : ExtSpec} (hS : S.ReceptiveDeterminate)
    (ef : ExternalFunction) : ExtcallDeterm (externalCall S ef) := by
  cases ef with
  | EF_external name sg => exact hS.externalFunctionsDeterm name sg
  | EF_builtin name sg | EF_runtime name sg => exact builtinOrExternalSem_determ hS name sg
  | EF_vload chunk => exact volatileLoadSem_determ chunk
  | EF_vstore chunk => exact volatileStoreSem_determ chunk
  | EF_malloc => exact extcallMallocSem_determ
  | EF_free => exact extcallFreeSem_determ
  | EF_memcpy sz al => exact extcallMemcpySem_determ sz al
  | EF_annot _ text tys => exact extcallAnnotSem_determ text tys
  | EF_annot_val _ text ty => exact extcallAnnotValSem_determ text ty
  | EF_inline_asm text sg _ => exact hS.inlineAssemblyDeterm text sg
  | EF_debug => exact extcallDebugSem_determ

end CompCert

namespace CompCert

/-- `external_call_determ` for every external function at one symbol
environment.  This is the form used by the determinacy proofs of the
languages, whose transitions call external functions at the environment of
their own program. -/
def ExternalCallDetermAt (S : ExtSpec) (ge : Senv) : Prop :=
  ∀ ef vargs m t₁ vres₁ m₁ t₂ vres₂ m₂,
    externalCall S ef ge vargs m t₁ vres₁ m₁ →
    externalCall S ef ge vargs m t₂ vres₂ m₂ →
    MatchTraces ge t₁ t₂ ∧ (t₁ = t₂ → vres₁ = vres₂ ∧ m₁ = m₂)

theorem ExtSpec.ReceptiveDeterminate.determAt {S : ExtSpec} (hS : S.ReceptiveDeterminate)
    {ge : Senv} (hwf : Senv.Wf ge) : ExternalCallDetermAt S ge :=
  fun ef vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ h₁ h₂ =>
    externalCall_determ hS ef ge vargs m t₁ vres₁ m₁ t₂ vres₂ m₂ hwf h₁ h₂

theorem MatchTraces.e0 {ge : Senv} : MatchTraces ge E0 E0 := .nil

end CompCert

namespace CompCert
namespace Senv

/-- CompCert's `fsim_public_preserved` / `bsim_public_preserved` between two
symbol environments: `ge₂` has exactly the public symbols of `ge₁`.  Trace
matching depends on the symbol environment only through its public symbols
(`MatchTraces.preserved`). -/
def PublicPreserved (ge₁ ge₂ : Senv) : Prop :=
  ∀ id, ge₂.publicSymbol id = ge₁.publicSymbol id

namespace PublicPreserved

theorem refl (ge : Senv) : PublicPreserved ge ge := fun _ => rfl

theorem trans {ge₁ ge₂ ge₃ : Senv} (h₁₂ : PublicPreserved ge₁ ge₂)
    (h₂₃ : PublicPreserved ge₂ ge₃) : PublicPreserved ge₁ ge₃ :=
  fun id => (h₂₃ id).trans (h₁₂ id)

/-- Equal symbol environments (the usual `senvPreserved` lemma of a pass,
stated target = source) preserve public symbols. -/
theorem of_eq {ge₁ ge₂ : Senv} (h : ge₂ = ge₁) : PublicPreserved ge₁ ge₂ := by
  subst h
  exact refl _

end PublicPreserved
end Senv
end CompCert
