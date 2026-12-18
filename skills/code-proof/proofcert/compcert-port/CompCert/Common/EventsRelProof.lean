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
from 2026-09-26 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.EventsRel
import CompCert.Common.MemoryExtendsProof
import CompCert.Common.SenvProof
import CompCert.Common.MemoryProof
import CompCert.Common.MemoryWf

/-!
# Injection properties of external calls

This module is the proof-oriented companion of `EventsRel`.  Assumptions about
truly external functions and inline assembly are explicit fields of
`ExtSpec.Properties`; the built-in cases are proved or isolated as named
obligations when the current memory library does not yet provide the required
simulation lemma.
-/

namespace CompCert

namespace Senv

/-- CompCert's `symbols_inject`. -/
structure SymbolsInject (f : MemInj) (ge₁ ge₂ : Senv) : Prop where
  publicSymbols : ∀ id, ge₂.publicSymbol id = ge₁.publicSymbol id
  mappedSymbols : ∀ id b₁ b₂ delta,
    f b₁ = some (b₂, delta) → ge₁.findSymbol id = some b₁ →
    delta = 0 ∧ ge₂.findSymbol id = some b₂
  publicMapped : ∀ id b₁,
    ge₁.publicSymbol id = true → ge₁.findSymbol id = some b₁ →
    ∃ b₂, f b₁ = some (b₂, 0) ∧ ge₂.findSymbol id = some b₂
  volatileSymbols : ∀ b₁ b₂ delta,
    f b₁ = some (b₂, delta) →
    ge₂.blockIsVolatile b₂ = ge₁.blockIsVolatile b₁

end Senv

theorem eventvalMatch_inject {f : MemInj} {ge₁ ge₂ : Senv}
    (hs : Senv.SymbolsInject f ge₁ ge₂) {ev : Eventval} {ty : Typ} {v₁ v₂ : Val}
    (he : EventvalMatch ge₁ ev ty v₁) (hv : Val.Inject f v₁ v₂) :
    EventvalMatch ge₂ ev ty v₂ := by
  cases he with
  | ev_match_int i => cases hv; exact .ev_match_int i
  | ev_match_long i => cases hv; exact .ev_match_long i
  | ev_match_float x => cases hv; exact .ev_match_float x
  | ev_match_single x => cases hv; exact .ev_match_single x
  | ev_match_ptr id b ofs hpub hfind =>
      cases hv with
      | ptr _ _ b₂ ofs₂ delta hm ho =>
          obtain ⟨hdelta, hfind₂⟩ := hs.mappedSymbols id b b₂ delta hm hfind
          subst delta
          have ho' : ofs₂ = ofs := by
            simpa [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr] using ho
          rw [ho']
          apply EventvalMatch.ev_match_ptr id b₂ ofs
          · rw [hs.publicSymbols id]
            exact hpub
          · exact hfind₂

theorem eventvalMatch_inject_exists {f : MemInj} {ge₁ ge₂ : Senv}
    (hs : Senv.SymbolsInject f ge₁ ge₂) {ev : Eventval} {ty : Typ} {v₁ : Val}
    (he : EventvalMatch ge₁ ev ty v₁) :
    ∃ v₂, EventvalMatch ge₂ ev ty v₂ ∧ Val.Inject f v₁ v₂ := by
  cases he with
  | ev_match_int i => exact ⟨.Vint i, .ev_match_int i, .int i⟩
  | ev_match_long i => exact ⟨.Vlong i, .ev_match_long i, .long i⟩
  | ev_match_float x => exact ⟨.Vfloat x, .ev_match_float x, .float x⟩
  | ev_match_single x => exact ⟨.Vsingle x, .ev_match_single x, .single x⟩
  | ev_match_ptr id b ofs hpub hfind =>
      obtain ⟨b₂, hm, hfind₂⟩ := hs.publicMapped id b hpub hfind
      refine ⟨.Vptr b₂ ofs, ?_, ?_⟩
      · apply EventvalMatch.ev_match_ptr id b₂ ofs
        · rw [hs.publicSymbols id]
          exact hpub
        · exact hfind₂
      · exact .ptr b ofs b₂ ofs 0 hm
          (by simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr])

theorem eventvalListMatch_inject {f : MemInj} {ge₁ ge₂ : Senv}
    (hs : Senv.SymbolsInject f ge₁ ge₂) {evs : List Eventval} {tys : List Typ}
    {vs₁ vs₂ : List Val} (he : EventvalListMatch ge₁ evs tys vs₁)
    (hv : Val.InjectList f vs₁ vs₂) : EventvalListMatch ge₂ evs tys vs₂ := by
  induction he generalizing vs₂ with
  | evl_match_nil => cases hv; exact .evl_match_nil
  | evl_match_cons ev evs ty tys v vs hev _ ih =>
      cases hv with
      | cons hv₁ hvrest =>
          constructor
          · exact eventvalMatch_inject hs hev hv₁
          · exact ih hvrest

/-- Volatile loads commute with injection.  The explicit maximal-permission
    premise is needed only for the nonvolatile constructor; ordinary CompCert
    memories provide it implicitly, while this port's raw `Mem` type does not
    carry that invariant. -/
theorem volatileLoad_inject {f : MemInj} {ge₁ ge₂ : Senv}
    (hs : Senv.SymbolsInject f ge₁ ge₂) {chunk : MemoryChunk}
    {m₁ m₂ : Mem} {b₁ b₂ : Block} {ofs₁ ofs₂ : Ptrofs} {t : Trace} {v₁ : Val}
    (hl : VolatileLoad ge₁ chunk m₁ b₁ ofs₁ t v₁)
    (hp : Val.Inject f (.Vptr b₁ ofs₁) (.Vptr b₂ ofs₂))
    (hm : Mem.Inject f m₁ m₂)
    (hmax : ge₁.blockIsVolatile b₁ = false →
      Mem.rangePerm m₁ b₁ (Ptrofs.unsigned ofs₁)
        (Ptrofs.unsigned ofs₁ + chunk.size) .Max .Readable = true) :
    ∃ v₂, VolatileLoad ge₂ chunk m₂ b₂ ofs₂ t v₂ ∧ Val.Inject f v₁ v₂ := by
  cases hp with
  | ptr _ _ b₂ ofs₂ delta hmap hoff =>
      cases hl with
      | volatile_load_vol id ev v hvol hfind hevent =>
          obtain ⟨hdelta, hfind₂⟩ := hs.mappedSymbols id b₁ b₂ delta hmap hfind
          subst delta
          have hoff' : ofs₂ = ofs₁ := by
            simpa [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr] using hoff
          rw [hoff']
          obtain ⟨v₂, hevent₂, hinj₂⟩ := eventvalMatch_inject_exists hs hevent
          refine ⟨Val.loadResult chunk v₂, ?_, Val.loadResult_inject chunk hinj₂⟩
          apply VolatileLoad.volatile_load_vol chunk m₂ b₂ ofs₁ id ev v₂
          · rw [hs.volatileSymbols b₁ b₂ 0 hmap]
            exact hvol
          · exact hfind₂
          · exact hevent₂
      | volatile_load_nonvol v hvol hload =>
          have hmr := hmax hvol
          obtain ⟨v₂, hload₂, hinj₂⟩ := Mem.load_inject_of_max hm hmap hmr hload
          have hsize : 0 < chunk.size := by cases chunk <;> decide
          have hfirst := Mem.rangePerm_first
            (show Ptrofs.unsigned ofs₁ < Ptrofs.unsigned ofs₁ + chunk.size by omega) hmr
          have haddr := Mem.address_inject hm ofs₁ hmap
            (Or.inl (Mem.perm_readable_nonempty hfirst))
          refine ⟨v₂, ?_, hinj₂⟩
          apply VolatileLoad.volatile_load_nonvol
          · rw [hs.volatileSymbols b₁ b₂ delta hmap]
            exact hvol
          · rw [hoff, haddr]
            exact hload₂

/-- The volatile (observable) store case commutes with injection without a
    target-store lemma, since it leaves memory unchanged. -/
theorem volatileStore_inject_of_volatile {f : MemInj} {ge₁ ge₂ : Senv}
    (hs : Senv.SymbolsInject f ge₁ ge₂) {chunk : MemoryChunk}
    {m₁ m₂ : Mem} {b₁ b₂ : Block} {ofs₁ ofs₂ : Ptrofs} {v₁ v₂ : Val}
    {t : Trace} {m₁' : Mem}
    (hst : VolatileStore ge₁ chunk m₁ b₁ ofs₁ v₁ t m₁')
    (hvol : ge₁.blockIsVolatile b₁ = true)
    (hp : Val.Inject f (.Vptr b₁ ofs₁) (.Vptr b₂ ofs₂))
    (hv : Val.Inject f v₁ v₂) (hm : Mem.Inject f m₁ m₂) :
    VolatileStore ge₂ chunk m₂ b₂ ofs₂ v₂ t m₂ ∧ Mem.Inject f m₁' m₂ := by
  cases hp with
  | ptr _ _ b₂ ofs₂ delta hmap hoff =>
      cases hst with
      | volatile_store_vol id ev v _ hfind hevent =>
          obtain ⟨hdelta, hfind₂⟩ := hs.mappedSymbols id b₁ b₂ delta hmap hfind
          subst delta
          have hoff' : ofs₂ = ofs₁ := by
            simpa [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr] using hoff
          rw [hoff']
          constructor
          · apply VolatileStore.volatile_store_vol chunk m₂ b₂ ofs₁ id ev v₂
            · rw [hs.volatileSymbols b₁ b₂ 0 hmap]
              exact hvol
            · exact hfind₂
            · exact eventvalMatch_inject hs hevent (Val.loadResult_inject chunk hv)
          · exact hm
      | volatile_store_nonvol _ _ hnotvol _ =>
          rw [hvol] at hnotvol
          contradiction

/-! ## Memory growth -/

/-- The `nextblock` component of CompCert's external-call properties. -/
def ExtcallNextblock (sem : ExtcallSem) : Prop :=
  ∀ ge vargs m₁ t vres m₂, sem ge vargs m₁ t vres m₂ → m₁.nextblock ≤ m₂.nextblock

/-- Preservation of the proof-only invariants carried by actual CompCert
memories. -/
def ExtcallPreservesWf (sem : ExtcallSem) : Prop :=
  ∀ ge vargs m₁ t vres m₂, sem ge vargs m₁ t vres m₂ → Mem.Wf m₁ → Mem.Wf m₂

theorem volatileLoadSem_nextblock (chunk : MemoryChunk) :
    ExtcallNextblock (VolatileLoadSem chunk) := by
  intro ge vargs m₁ t vres m₂ h
  cases h
  exact Nat.le_refl _

theorem volatileStoreSem_nextblock (chunk : MemoryChunk) :
    ExtcallNextblock (VolatileStoreSem chunk) := by
  intro ge vargs m₁ t vres m₂ h
  cases h with
  | volatile_store_sem_intro b ofs m v t m' hs =>
      cases hs with
      | volatile_store_vol => exact Nat.le_refl _
      | volatile_store_nonvol _ _ _ hstore =>
          exact Nat.le_of_eq (Mem.nextblock_store hstore).symm

theorem extcallMallocSem_nextblock : ExtcallNextblock ExtcallMallocSem := by
  intro ge vargs m₁ t vres m₂ h
  cases h with
  | extcall_malloc_sem_intro sz _ m' b _ halloc hstore =>
      have ha := congrArg (fun x => x.1.nextblock) halloc
      simp only [Mem.nextblock_alloc] at ha
      have hs := Mem.nextblock_store hstore
      rw [hs, ← ha]
      exact Nat.le_succ _

theorem extcallFreeSem_nextblock : ExtcallNextblock ExtcallFreeSem := by
  intro ge vargs m₁ t vres m₂ h
  cases h with
  | extcall_free_sem_ptr _ _ _ _ _ _ hfree =>
      exact Nat.le_of_eq (Mem.nextblock_free hfree).symm
  | extcall_free_sem_null => exact Nat.le_refl _

theorem extcallMemcpySem_nextblock (sz al : Int) :
    ExtcallNextblock (ExtcallMemcpySem sz al) := by
  intro ge vargs m₁ t vres m₂ h
  cases h
  apply Nat.le_of_eq
  symm
  apply Mem.nextblock_storebytes
  assumption

theorem extcallAnnotSem_nextblock (text : String) (tys : List Typ) :
    ExtcallNextblock (ExtcallAnnotSem text tys) := by
  intro ge vargs m₁ t vres m₂ h
  cases h
  exact Nat.le_refl _

theorem extcallAnnotValSem_nextblock (text : String) (ty : Typ) :
    ExtcallNextblock (ExtcallAnnotValSem text ty) := by
  intro ge vargs m₁ t vres m₂ h
  cases h
  exact Nat.le_refl _

theorem extcallDebugSem_nextblock : ExtcallNextblock ExtcallDebugSem := by
  intro ge vargs m₁ t vres m₂ h
  cases h
  exact Nat.le_refl _

theorem knownBuiltinSem_nextblock (bf : StandardBuiltin) :
    ExtcallNextblock (KnownBuiltinSem bf) := by
  intro ge vargs m₁ t vres m₂ h
  cases h
  exact Nat.le_refl _

/-! ## Explicit hypotheses for opaque external semantics -/

/-- CompCert's `ec_mem_inject` quantified over all raw `Mem` records, including
    those violating the erased `mkmem` invariants.  This is only a convenient
    sufficient condition (`extcallInjectWf_of_inject`) for semantics that do
    not modify memory; the faithful property is `ExtcallInjectWf` below. -/
def ExtcallInject (sem : ExtcallSem) : Prop :=
  ∀ ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂,
    Senv.SymbolsInject f ge₁ ge₂ →
    sem ge₁ vargs₁ m₁ t vres₁ m₂ →
    Mem.Inject f m₁ m₁' →
    Val.InjectList f vargs₁ vargs₂ →
    ∃ f' vres₂ m₂',
      sem ge₂ vargs₂ m₁' t vres₂ m₂' ∧
      Val.Inject f' vres₁ vres₂ ∧
      Mem.Inject f' m₂ m₂' ∧
      Mem.UnchangedOn (Mem.LocUnmapped f) m₁ m₂ ∧
      Mem.UnchangedOn (Mem.LocOutOfReach f m₁) m₁' m₂' ∧
      MemInj.Incr f f' ∧
      Mem.InjectSeparated f f' m₁ m₁'

private theorem injectSeparated_refl (f : MemInj) (m₁ m₂ : Mem) :
    Mem.InjectSeparated f f m₁ m₂ := by
  intro b₁ b₂ delta hnone hsome
  rw [hnone] at hsome
  contradiction

theorem extcallAnnotSem_inject (text : String) (tys : List Typ) :
    ExtcallInject (ExtcallAnnotSem text tys) := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ hs hcall hm hargs
  cases hcall with
  | extcall_annot_sem_intro evs hevents =>
      refine ⟨f, .Vundef, m₁', ?_, .undef _, hm, ?_, ?_,
        MemInj.incr_refl f, injectSeparated_refl f m₁ m₁'⟩
      · exact .extcall_annot_sem_intro vargs₂ m₁' evs
          (eventvalListMatch_inject hs hevents hargs)
      · exact Mem.unchangedOn_refl _ _
      · exact Mem.unchangedOn_refl _ _

theorem extcallAnnotValSem_inject (text : String) (ty : Typ) :
    ExtcallInject (ExtcallAnnotValSem text ty) := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ hs hcall hm hargs
  cases hcall with
  | extcall_annot_val_sem_intro v m ev hevent =>
      cases hargs with
      | cons hv htail =>
          cases htail
          refine ⟨f, _, m₁', ?_, hv, hm, ?_, ?_,
            MemInj.incr_refl f, injectSeparated_refl f m₁ m₁'⟩
          · exact .extcall_annot_val_sem_intro _ _ ev
              (eventvalMatch_inject hs hevent hv)
          · exact Mem.unchangedOn_refl _ _
          · exact Mem.unchangedOn_refl _ _

theorem extcallDebugSem_inject : ExtcallInject ExtcallDebugSem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ hs hcall hm hargs
  cases hcall
  refine ⟨f, .Vundef, m₁', .extcall_debug_sem_intro vargs₂ m₁', .undef _, hm,
    Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _,
    MemInj.incr_refl f, injectSeparated_refl f m₁ m₁'⟩

/-- CompCert's `ec_mem_inject`.  In Rocq, `mem` carries the `mkmem` proof
fields (`access_max`, `nextblock_noaccess`, `contents_default`), so the
property only ranges over memories satisfying them.  The Lean `Mem` record
erases these fields, hence the explicit `Mem.Wf` premises on both source
memories; the conclusion records `Mem.Wf` of both result memories, which Rocq
obtains from their type.  The raw `ExtcallInject` above also ranges over
records violating `Mem.Wf`.  An external that, on some one-block memory,
replaces a readable `Byte` with a different `Byte` does not satisfy it, and
`ExtcallMemcpySem` is such an external (branch `scm/libc`, not merged,
`Testing/RawInjectNoWrite`). -/
def ExtcallInjectWf (sem : ExtcallSem) : Prop :=
  ∀ ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂,
    Senv.SymbolsInject f ge₁ ge₂ →
    sem ge₁ vargs₁ m₁ t vres₁ m₂ →
    Mem.Inject f m₁ m₁' →
    Val.InjectList f vargs₁ vargs₂ →
    Mem.Wf m₁ → Mem.Wf m₁' →
    ∃ f' vres₂ m₂',
      sem ge₂ vargs₂ m₁' t vres₂ m₂' ∧
      Val.Inject f' vres₁ vres₂ ∧
      Mem.Inject f' m₂ m₂' ∧
      Mem.UnchangedOn (Mem.LocUnmapped f) m₁ m₂ ∧
      Mem.UnchangedOn (Mem.LocOutOfReach f m₁) m₁' m₂' ∧
      MemInj.Incr f f' ∧
      Mem.InjectSeparated f f' m₁ m₁' ∧
      Mem.Wf m₂ ∧ Mem.Wf m₂'

/-- The raw form, together with preservation of `Mem.Wf`, gives the Wf form. -/
theorem extcallInjectWf_of_inject (sem : ExtcallSem) (hinj : ExtcallInject sem)
    (hpreserve : ExtcallPreservesWf sem) : ExtcallInjectWf sem := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂
    hs hcall hm hargs hwf₁ hwf₁'
  obtain ⟨f', vres₂, m₂', hcall₂, hv, hmem, hu₁, hu₂, hincr, hsep⟩ :=
    hinj ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂
      hs hcall hm hargs
  exact ⟨f', vres₂, m₂', hcall₂, hv, hmem, hu₁, hu₂, hincr, hsep,
    hpreserve ge₁ vargs₁ m₁ t vres₁ m₂ hcall hwf₁,
    hpreserve ge₂ vargs₂ m₁' t vres₂ m₂' hcall₂ hwf₁'⟩

/-! ## Result typing and maximal permissions -/

/-- CompCert's exact `ec_well_typed`, retaining the refined result type. -/
def ExtcallWellTyped (sem : ExtcallSem) (sg : Signature) : Prop :=
  ∀ ge args m trace result m', sem ge args m trace result m' →
    Val.hasRettype result sg.sigRes = true

/-- CompCert's `ec_max_perm`. -/
def ExtcallMaxPerm (sem : ExtcallSem) : Prop :=
  ∀ ge args m trace result m', sem ge args m trace result m' →
    ∀ b ofs p, Mem.validBlock m b = true →
      Mem.perm m' b ofs .Max p = true → Mem.perm m b ofs .Max p = true

/-- CompCert's `ec_readonly`: an external call cannot change bytes at source
locations that were not maximally writable. -/
def ExtcallReadonly (sem : ExtcallSem) : Prop :=
  ∀ ge args m trace result m' b ofs size bytes,
    sem ge args m trace result m' →
    Mem.Wf m →
    Mem.validBlock m b = true →
    Mem.loadbytes m' b ofs size = some bytes →
    (∀ i, ofs ≤ i → i < ofs + size →
      Mem.perm m b i .Max .Writable = false) →
    Mem.loadbytes m b ofs size = some bytes

/-- CompCert's `ec_mem_extends`, with memory well-formedness bundled in
`Mem.Extends` because it is erased from the executable Lean memory record. -/
def ExtcallMemExtends (sem : ExtcallSem) : Prop :=
  ∀ ge args m₁ trace result m₂ m₁' targetArgs,
    sem ge args m₁ trace result m₂ →
    Mem.Extends m₁ m₁' →
    Val.LessdefList args targetArgs →
    ∃ targetResult m₂',
      sem ge targetArgs m₁' trace targetResult m₂' ∧
      Val.Lessdef result targetResult ∧ Mem.Extends m₂ m₂'

namespace ExtSpec

/-- The currently needed fragment of `external_functions_properties` and
    `inline_assembly_properties`.  Rocq's `mem` carries the `mkmem`
    invariants erased from the Lean record; properties that rely on them take
    explicit `Mem.Wf` premises (`ExtcallInjectWf`, `ExtcallReadonly`) or
    bundle them (`Mem.Extends`). -/
structure Properties (S : ExtSpec) : Prop where
  externalFunctionsNextblock :
    ∀ name sg, ExtcallNextblock (S.externalFunctionsSem name sg)
  inlineAssemblyNextblock :
    ∀ text sg, ExtcallNextblock (S.inlineAssemblySem text sg)
  externalFunctionsInject :
    ∀ name sg, ExtcallInjectWf (S.externalFunctionsSem name sg)
  inlineAssemblyInject :
    ∀ text sg, ExtcallInjectWf (S.inlineAssemblySem text sg)
  externalFunctionsPreservesWf :
    ∀ name sg, ExtcallPreservesWf (S.externalFunctionsSem name sg)
  inlineAssemblyPreservesWf :
    ∀ text sg, ExtcallPreservesWf (S.inlineAssemblySem text sg)
  externalFunctionsWellTyped :
    ∀ name sg, ExtcallWellTyped (S.externalFunctionsSem name sg) sg
  inlineAssemblyWellTyped :
    ∀ text sg, ExtcallWellTyped (S.inlineAssemblySem text sg) sg
  externalFunctionsMaxPerm :
    ∀ name sg, ExtcallMaxPerm (S.externalFunctionsSem name sg)
  inlineAssemblyMaxPerm :
    ∀ text sg, ExtcallMaxPerm (S.inlineAssemblySem text sg)
  externalFunctionsReadonly :
    ∀ name sg, ExtcallReadonly (S.externalFunctionsSem name sg)
  inlineAssemblyReadonly :
    ∀ text sg, ExtcallReadonly (S.inlineAssemblySem text sg)
  externalFunctionsMemExtends :
    ∀ name sg, ExtcallMemExtends (S.externalFunctionsSem name sg)
  inlineAssemblyMemExtends :
    ∀ text sg, ExtcallMemExtends (S.inlineAssemblySem text sg)

end ExtSpec

theorem builtinOrExternalSem_nextblock (S : ExtSpec) (hS : S.Properties)
    (name : String) (sg : Signature) : ExtcallNextblock (builtinOrExternalSem S name sg) := by
  unfold builtinOrExternalSem
  split
  · exact knownBuiltinSem_nextblock _
  · exact hS.externalFunctionsNextblock name sg

theorem externalCall_nextblock (S : ExtSpec) (hS : S.Properties)
    (ef : ExternalFunction) : ExtcallNextblock (externalCall S ef) := by
  cases ef with
  | EF_external name sg => exact hS.externalFunctionsNextblock name sg
  | EF_builtin name sg | EF_runtime name sg =>
      exact builtinOrExternalSem_nextblock S hS name sg
  | EF_vload chunk => exact volatileLoadSem_nextblock chunk
  | EF_vstore chunk => exact volatileStoreSem_nextblock chunk
  | EF_malloc => exact extcallMallocSem_nextblock
  | EF_free => exact extcallFreeSem_nextblock
  | EF_memcpy sz al => exact extcallMemcpySem_nextblock sz al
  | EF_annot _ text tys => exact extcallAnnotSem_nextblock text tys
  | EF_annot_val _ text ty => exact extcallAnnotValSem_nextblock text ty
  | EF_inline_asm text sg _ => exact hS.inlineAssemblyNextblock text sg
  | EF_debug => exact extcallDebugSem_nextblock

end CompCert
