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
from 2026-09-27 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.EventsBuiltinPureProof
import CompCert.Common.MemoryExtendsProof

/-! Preservation of external-call semantics by memory extension. -/

namespace CompCert

private theorem lessdefEqOfDefined {v tv : Val} (h : Val.Lessdef v tv)
    (hne : v ≠ .Vundef) : tv = v := by
  cases h with
  | refl => rfl
  | undef => contradiction

private theorem loadResultLessdef (chunk : MemoryChunk) {v tv : Val}
    (h : Val.Lessdef v tv) :
    Val.Lessdef (Val.loadResult chunk v) (Val.loadResult chunk tv) :=
  Val.Lessdef.ofInjectId (Val.loadResult_inject chunk h.toInjectId)

private theorem eventvalMatchLessdef {ge : Senv} {ev : Eventval} {ty : Typ}
    {v tv : Val} (he : EventvalMatch ge ev ty v) (hv : Val.Lessdef v tv) :
    EventvalMatch ge ev ty tv := by
  cases he <;> cases hv <;> constructor <;> assumption

private theorem eventvalListMatchLessdef {ge : Senv} {evs : List Eventval}
    {tys : List Typ} {values targetValues : List Val}
    (he : EventvalListMatch ge evs tys values)
    (hv : Val.LessdefList values targetValues) :
    EventvalListMatch ge evs tys targetValues := by
  induction he generalizing targetValues with
  | evl_match_nil => cases hv; exact .evl_match_nil
  | evl_match_cons _ _ _ _ _ _ hhead _ ih =>
      cases hv with
      | cons hvhead hvtail =>
          exact .evl_match_cons _ _ _ _ _ _
            (eventvalMatchLessdef hhead hvhead) (ih hvtail)

theorem knownBuiltinSemMemExtends (bf : StandardBuiltin) :
    ExtcallMemExtends (KnownBuiltinSem bf) := by
  intro ge args m₁ trace result m₂ m₁' targetArgs hcall hmem hargs
  cases hcall with
  | known_builtin_sem_intro _ _ hsem =>
      obtain ⟨targetResult, htsem, hresult⟩ :=
        builtinFunctionSem_inject MemInj.id bf hargs.toInjectListId hsem
      exact ⟨targetResult, m₁', .known_builtin_sem_intro targetArgs targetResult m₁' htsem,
        Val.Lessdef.ofInjectId hresult, hmem⟩

theorem volatileLoadSemMemExtends (chunk : MemoryChunk) :
    ExtcallMemExtends (VolatileLoadSem chunk) := by
  intro ge args m₁ trace result m₂ m₁' targetArgs hcall hmem hargs
  cases hcall with
  | volatile_load_sem_intro b ofs _ _ _ hload =>
      cases hargs with
      | cons hptr htail =>
          cases htail
          cases hptr
          cases hload with
          | volatile_load_vol id ev v hvol hfind hevent =>
              exact ⟨Val.loadResult chunk v, m₁',
                .volatile_load_sem_intro b ofs m₁'
                  [.Event_vload chunk id ofs ev] _
                  (.volatile_load_vol chunk m₁' b ofs id ev v hvol hfind hevent),
                .refl _, hmem⟩
          | volatile_load_nonvol v hvol hload =>
              obtain ⟨tv, htload, hv⟩ := Mem.loadExtends hmem hload
              exact ⟨tv, m₁',
                .volatile_load_sem_intro b ofs m₁' E0 tv
                  (.volatile_load_nonvol chunk m₁' b ofs tv hvol htload),
                hv, hmem⟩

theorem volatileStoreSemMemExtends (chunk : MemoryChunk) :
    ExtcallMemExtends (VolatileStoreSem chunk) := by
  intro ge args m₁ trace result m₂ m₁' targetArgs hcall hmem hargs
  cases hcall with
  | volatile_store_sem_intro b ofs _ v _ _ hstore =>
      cases hargs with
      | cons hptr htail =>
          cases htail with
          | cons hv hnil =>
              cases hnil
              have hptrEq : ∀ tv, Val.Lessdef (.Vptr b ofs) tv → tv = .Vptr b ofs := by
                intro tv hp; cases hp; rfl
              rename_i targetPtr targetValue
              have hpEq := hptrEq targetPtr hptr
              subst targetPtr
              cases hstore with
              | volatile_store_vol id ev sourceValue hvol hfind hevent =>
                  have hevent' := eventvalMatchLessdef hevent (loadResultLessdef chunk hv)
                  exact ⟨.Vundef, m₁',
                    .volatile_store_sem_intro b ofs m₁' targetValue
                      [.Event_vstore chunk id ofs ev] m₁'
                      (.volatile_store_vol chunk m₁' b ofs id ev targetValue hvol hfind hevent'),
                    .refl _, hmem⟩
              | volatile_store_nonvol sourceValue sourceMem hvol hs =>
                  obtain ⟨tm', hts, hext⟩ := Mem.storeExtends hmem hs hv
                  exact ⟨.Vundef, tm',
                    .volatile_store_sem_intro b ofs m₁' targetValue E0 tm'
                      (.volatile_store_nonvol chunk m₁' b ofs targetValue tm' hvol hts),
                    .refl _, hext⟩

theorem extcallAnnotSemMemExtends (text : String) (types : List Typ) :
    ExtcallMemExtends (ExtcallAnnotSem text types) := by
  intro ge args m₁ trace result m₂ m₁' targetArgs hcall hmem hargs
  cases hcall with
  | extcall_annot_sem_intro events hevents =>
      exact ⟨.Vundef, m₁',
        .extcall_annot_sem_intro targetArgs m₁' events
          (eventvalListMatchLessdef hevents hargs), .refl _, hmem⟩

theorem extcallAnnotValSemMemExtends (text : String) (type : Typ) :
    ExtcallMemExtends (ExtcallAnnotValSem text type) := by
  intro ge args m₁ trace result m₂ m₁' targetArgs hcall hmem hargs
  cases hcall with
  | extcall_annot_val_sem_intro value _ event hevent =>
      cases hargs with
      | cons hv htail =>
          cases htail
          exact ⟨_, m₁',
            .extcall_annot_val_sem_intro _ _ event (eventvalMatchLessdef hevent hv),
            hv, hmem⟩

theorem extcallDebugSemMemExtends : ExtcallMemExtends ExtcallDebugSem := by
  intro ge args m₁ trace result m₂ m₁' targetArgs hcall hmem hargs
  cases hcall
  exact ⟨.Vundef, m₁', .extcall_debug_sem_intro targetArgs m₁', .refl _, hmem⟩

theorem extcallMallocSemMemExtends : ExtcallMemExtends ExtcallMallocSem := by
  intro ge args m₁ trace result m₂ m₁' targetArgs hcall hmem hargs
  cases hcall with
  | extcall_malloc_sem_intro size _ allocated b resultMem halloc hstore =>
      cases hargs with
      | cons harg htail =>
          cases htail
          have hdefined : Val.Vptrofs size ≠ .Vundef := by
            simp [Val.Vptrofs, Archi.ptr64]
          cases harg
          obtain ⟨targetAllocated, htalloc, hext₁⟩ :=
            Mem.allocExtends hmem halloc (Int.le_refl _) (Int.le_refl _)
          obtain ⟨targetMem, htstore, hext₂⟩ :=
            Mem.storeExtends hext₁ hstore (.refl _)
          exact ⟨.Vptr b Ptrofs.zero, targetMem,
            .extcall_malloc_sem_intro size m₁' targetAllocated b targetMem htalloc htstore,
            .refl _, hext₂⟩

private theorem blockPosOfLoad (hwf : Mem.Wf m) {chunk : MemoryChunk}
    {b : Block} {ofs : Int} {v : Val} (hload : Mem.load chunk m b ofs = some v) : 1 ≤ b := by
  unfold Mem.load at hload
  split at hload
  · rename_i hva
    have hsize : 0 < chunk.size := by cases chunk <;> decide
    have hp : Mem.perm m b ofs .Cur .Readable = true := by
      have hparts : Mem.rangePerm m b ofs (ofs + chunk.size) .Cur .Readable = true ∧
          zdivides chunk.align ofs = true := by
        simpa only [Mem.validAccess, Bool.and_eq_true] using hva
      exact Mem.rangePerm_first (by omega) hparts.1
    exact hwf.block_pos_of_perm hp
  · contradiction

theorem extcallFreeSemMemExtends : ExtcallMemExtends ExtcallFreeSem := by
  intro ge args m₁ trace result m₂ m₁' targetArgs hcall hmem hargs
  cases hcall with
  | extcall_free_sem_null =>
      cases hargs with
      | cons harg htail =>
          cases htail
          have hdefined : Val.Vnullptr ≠ .Vundef := by simp [Val.Vnullptr, Archi.ptr64]
          cases harg
          exact ⟨.Vundef, m₁', .extcall_free_sem_null m₁', .refl _, hmem⟩
  | extcall_free_sem_ptr b lo size _ resultMem hload hfree =>
      cases hargs with
      | cons harg htail =>
          cases htail
          cases harg
          obtain ⟨loaded, htload, hloaded⟩ := Mem.loadExtends hmem hload
          have hvalue : loaded = Val.Vptrofs size :=
            lessdefEqOfDefined hloaded (by simp [Val.Vptrofs, Archi.ptr64])
          subst loaded
          have hpos := blockPosOfLoad hmem.sourceWf hload
          obtain ⟨targetMem, htfree, hext⟩ := Mem.freeParallelExtends hpos hmem hfree
          exact ⟨.Vundef, targetMem,
            .extcall_free_sem_ptr b lo size m₁' targetMem htload htfree,
            .refl _, hext⟩

theorem extcallMemcpySemMemExtends (size align : Int) :
    ExtcallMemExtends (ExtcallMemcpySem size align) := by
  intro ge args m₁ trace result m₂ m₁' targetArgs hcall hmem hargs
  cases hcall with
  | extcall_memcpy_sem_intro bdst odst bsrc osrc _ bytes resultMem
      halign hsize hdiv hsrc hdst hsep hload hstore =>
      cases hargs with
      | cons hdstArg htail =>
          cases htail with
          | cons hsrcArg hnil =>
              cases hnil
              cases hdstArg
              cases hsrcArg
              obtain ⟨targetBytes, htload, hbytes⟩ := Mem.loadbytesExtends hmem hload
              obtain ⟨targetMem, htstore, hext⟩ := Mem.storebytesExtends hmem hstore hbytes
              exact ⟨.Vundef, targetMem,
                .extcall_memcpy_sem_intro bdst odst bsrc osrc m₁' targetBytes targetMem
                  halign hsize hdiv hsrc hdst hsep htload htstore,
                .refl _, hext⟩

theorem builtinOrExternalSemMemExtends (S : ExtSpec) (hS : S.Properties)
    (name : String) (sig : Signature) :
    ExtcallMemExtends (builtinOrExternalSem S name sig) := by
  unfold builtinOrExternalSem
  split
  · exact knownBuiltinSemMemExtends _
  · exact hS.externalFunctionsMemExtends name sig

theorem externalCallMemExtends (S : ExtSpec) (hS : S.Properties)
    (ef : ExternalFunction) : ExtcallMemExtends (externalCall S ef) := by
  cases ef with
  | EF_external name sig => exact hS.externalFunctionsMemExtends name sig
  | EF_builtin name sig | EF_runtime name sig =>
      exact builtinOrExternalSemMemExtends S hS name sig
  | EF_vload chunk => exact volatileLoadSemMemExtends chunk
  | EF_vstore chunk => exact volatileStoreSemMemExtends chunk
  | EF_malloc => exact extcallMallocSemMemExtends
  | EF_free => exact extcallFreeSemMemExtends
  | EF_memcpy size align => exact extcallMemcpySemMemExtends size align
  | EF_annot _ text types => exact extcallAnnotSemMemExtends text types
  | EF_annot_val _ text type => exact extcallAnnotValSemMemExtends text type
  | EF_inline_asm text sig _ => exact hS.inlineAssemblyMemExtends text sig
  | EF_debug => exact extcallDebugSemMemExtends

end CompCert
