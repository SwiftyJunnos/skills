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
from 2026-09-28 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.EventsBuiltinMemoryProof
import CompCert.Common.MemoryUnchangedLoadProof

/-! CompCert's `ec_readonly` for all concrete external calls. -/

namespace CompCert

private theorem permMaxWritableOfFreeable {m : Mem} {b : Block} {ofs : Int}
    (h : Mem.perm m b ofs .Max .Freeable = true) :
    Mem.perm m b ofs .Max .Writable = true := by
  unfold Mem.perm permOrder' Permission.order Permission.rank at h ⊢
  cases hp : PMap.get b m.memAccess ofs .Max with
  | none => simp [hp] at h
  | some p => cases p <;> simp [hp] at h ⊢

private theorem readonlyStore {chunk : MemoryChunk} {m m' : Mem}
    {stored : Block} {storedOfs : Int} {value : Val}
    (hwf : Mem.Wf m) (hstore : Mem.store chunk m stored storedOfs value = some m')
    {b : Block} {ofs size : Int} {bytes : List Memval}
    (hb : Mem.validBlock m b = true)
    (hload : Mem.loadbytes m' b ofs size = some bytes)
    (hreadonly : ∀ i, ofs ≤ i → i < ofs + size →
      Mem.perm m b i .Max .Writable = false) :
    Mem.loadbytes m b ofs size = some bytes := by
  have hr : Mem.rangePerm m stored storedOfs (storedOfs + chunk.size)
      .Cur .Writable = true := by
    unfold Mem.store at hstore
    split at hstore
    · rename_i hva
      simp only [Mem.validAccess, Bool.and_eq_true] at hva
      exact hva.1
    · contradiction
  have hchunk : 0 < chunk.size := by cases chunk <;> decide
  have hpos := hwf.block_pos_of_perm (Mem.rangePerm_first (by omega) hr)
  let P : Mem.LocPred := fun block i =>
    Mem.perm m block i .Max .Writable = false
  have hu : Mem.UnchangedOn P m m' := storeUnchangedOn hpos hstore (by
    intro i hlo hhi hP
    have hp := rangePermAt hr hlo hhi
    have hpmax := hwf.cur_perm_implies_max hp
    rw [hP] at hpmax
    contradiction)
  exact Mem.loadbytesUnchangedOnInv hu hb hreadonly hload

private theorem readonlyStorebytes {m m' : Mem} {stored : Block}
    {storedOfs : Int} {storedBytes : List Memval}
    (hwf : Mem.Wf m)
    (hstore : Mem.storebytes m stored storedOfs storedBytes = some m')
    {b : Block} {ofs size : Int} {bytes : List Memval}
    (hb : Mem.validBlock m b = true)
    (hload : Mem.loadbytes m' b ofs size = some bytes)
    (hreadonly : ∀ i, ofs ≤ i → i < ofs + size →
      Mem.perm m b i .Max .Writable = false) :
    Mem.loadbytes m b ofs size = some bytes := by
  let P : Mem.LocPred := fun block i =>
    Mem.perm m block i .Max .Writable = false
  by_cases hempty : storedBytes = []
  · subst storedBytes
    exact Mem.loadbytesUnchangedOnInv (storebytesEmptyUnchangedOn P hstore)
      hb hreadonly hload
  · have hpos := Mem.storebytesBlockPositive hwf hempty hstore
    have hr := Mem.storebytes_rangePerm hstore
    have hu : Mem.UnchangedOn P m m' := storebytesUnchangedOn hpos hstore (by
      intro i hlo hhi hP
      have hp := rangePermAt hr hlo hhi
      have hpmax := hwf.cur_perm_implies_max hp
      rw [hP] at hpmax
      contradiction)
    exact Mem.loadbytesUnchangedOnInv hu hb hreadonly hload

private theorem readonlyFree {m m' : Mem} {freed : Block} {lo hi : Int}
    (hwf : Mem.Wf m) (hfree : Mem.free m freed lo hi = some m')
    {b : Block} {ofs size : Int} {bytes : List Memval}
    (hb : Mem.validBlock m b = true)
    (hload : Mem.loadbytes m' b ofs size = some bytes)
    (hreadonly : ∀ i, ofs ≤ i → i < ofs + size →
      Mem.perm m b i .Max .Writable = false) :
    Mem.loadbytes m b ofs size = some bytes := by
  have hr : Mem.rangePerm m freed lo hi .Cur .Freeable = true := by
    unfold Mem.free at hfree
    split at hfree
    · assumption
    · contradiction
  cases freed with
  | zero =>
      by_cases hlt : lo < hi
      · have hp := Mem.rangePerm_first hlt hr
        exact False.elim ((Nat.not_lt_zero 0) (hwf.block_pos_of_perm hp))
      · have heq : Mem.uncheckedFree m 0 lo hi = m := by
          unfold Mem.uncheckedFree
          simp only [PMap.set]
          rw [PTree.set.eq_def]
          simp
        unfold Mem.free at hfree
        rw [if_pos hr, heq] at hfree
        cases hfree
        exact hload
  | succ freed =>
      let P : Mem.LocPred := fun block i =>
        Mem.perm m block i .Max .Writable = false
      have hu : Mem.UnchangedOn P m m' := freeUnchangedOn (Nat.succ_pos freed)
        hfree (by
          intro i hlo hhi hP
          have hp := rangePermAt hr hlo hhi
          have hpmaxFree := hwf.cur_perm_implies_max hp
          have hpmax := permMaxWritableOfFreeable hpmaxFree
          rw [hP] at hpmax
          contradiction)
      exact Mem.loadbytesUnchangedOnInv hu hb hreadonly hload

theorem knownBuiltinSemReadonly (bf : StandardBuiltin) :
    ExtcallReadonly (KnownBuiltinSem bf) := by
  intro ge args m trace result m' b ofs size bytes hcall _ _ hload _
  cases hcall
  exact hload

theorem volatileLoadSemReadonly (chunk : MemoryChunk) :
    ExtcallReadonly (VolatileLoadSem chunk) := by
  intro ge args m trace result m' b ofs size bytes hcall _ _ hload _
  cases hcall
  exact hload

theorem volatileStoreSemReadonly (chunk : MemoryChunk) :
    ExtcallReadonly (VolatileStoreSem chunk) := by
  intro ge args m trace result m' b ofs size bytes hcall hwf hb hload hreadonly
  cases hcall with
  | volatile_store_sem_intro stored storedOfs m value trace m' hstore =>
      cases hstore with
      | volatile_store_vol => exact hload
      | volatile_store_nonvol =>
          apply readonlyStore hwf (by assumption) hb hload hreadonly

theorem extcallMallocSemReadonly : ExtcallReadonly ExtcallMallocSem := by
  intro ge args m trace result m' b ofs size bytes hcall _ hb hload hreadonly
  cases hcall with
  | extcall_malloc_sem_intro sz m ma allocated ms halloc hstore =>
      let P : Mem.LocPred := fun block i =>
        Mem.perm m block i .Max .Writable = false
      exact Mem.loadbytesUnchangedOnInv (allocStoreUnchanged (P := P) halloc hstore)
        hb hreadonly hload

theorem extcallFreeSemReadonly : ExtcallReadonly ExtcallFreeSem := by
  intro ge args m trace result m' b ofs size bytes hcall hwf hb hload hreadonly
  cases hcall with
  | extcall_free_sem_null => exact hload
  | extcall_free_sem_ptr freed lo allocationSize m m' _ hfree =>
      exact readonlyFree hwf hfree hb hload hreadonly

theorem extcallMemcpySemReadonly (size align : Int) :
    ExtcallReadonly (ExtcallMemcpySem size align) := by
  intro ge args m trace result m' b ofs n bytes hcall hwf hb hload hreadonly
  cases hcall with
  | extcall_memcpy_sem_intro dst dstOfs src srcOfs m copied m' _ _ _ _ _ _ _ hstore =>
      exact readonlyStorebytes hwf hstore hb hload hreadonly

theorem extcallAnnotSemReadonly (text : String) (types : List Typ) :
    ExtcallReadonly (ExtcallAnnotSem text types) := by
  intro ge args m trace result m' b ofs size bytes hcall _ _ hload _
  cases hcall
  exact hload

theorem extcallAnnotValSemReadonly (text : String) (type : Typ) :
    ExtcallReadonly (ExtcallAnnotValSem text type) := by
  intro ge args m trace result m' b ofs size bytes hcall _ _ hload _
  cases hcall
  exact hload

theorem extcallDebugSemReadonly : ExtcallReadonly ExtcallDebugSem := by
  intro ge args m trace result m' b ofs size bytes hcall _ _ hload _
  cases hcall
  exact hload

theorem builtinOrExternalSemReadonly (S : ExtSpec) (hS : S.Properties)
    (name : String) (sg : Signature) :
    ExtcallReadonly (builtinOrExternalSem S name sg) := by
  unfold builtinOrExternalSem
  split
  · exact knownBuiltinSemReadonly _
  · exact hS.externalFunctionsReadonly name sg

theorem externalCallReadonly (S : ExtSpec) (hS : S.Properties) :
    ∀ ef, ExtcallReadonly (externalCall S ef)
  | .EF_external name sg => hS.externalFunctionsReadonly name sg
  | .EF_builtin name sg | .EF_runtime name sg =>
      builtinOrExternalSemReadonly S hS name sg
  | .EF_vload chunk => volatileLoadSemReadonly chunk
  | .EF_vstore chunk => volatileStoreSemReadonly chunk
  | .EF_malloc => extcallMallocSemReadonly
  | .EF_free => extcallFreeSemReadonly
  | .EF_memcpy size align => extcallMemcpySemReadonly size align
  | .EF_annot _ text types => extcallAnnotSemReadonly text types
  | .EF_annot_val _ text type => extcallAnnotValSemReadonly text type
  | .EF_inline_asm text sg _ => hS.inlineAssemblyReadonly text sg
  | .EF_debug _ _ _ => extcallDebugSemReadonly

end CompCert
