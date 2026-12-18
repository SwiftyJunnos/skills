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
import CompCert.Common.EventsBuiltinMemoryProof

/-! Maximal-permission and result-typing fragments of external-call properties. -/

namespace CompCert

private theorem freeZeroEqCall {m m' : Mem} {lo hi : Int}
    (hfree : Mem.free m 0 lo hi = some m') : m' = m := by
  rw [Mem.free_result hfree]
  cases m with
  | mk contents access next =>
      cases access with
      | mk default tree =>
          simp only [Mem.uncheckedFree, PMap.set]
          congr 2
          rw [PTree.set.eq_def]
          simp

theorem volatileLoadSem_maxPerm (chunk : MemoryChunk) :
    ExtcallMaxPerm (VolatileLoadSem chunk) := by
  intro ge args m trace result m' hcall b ofs p _ hp
  cases hcall
  exact hp

theorem volatileStoreSem_maxPerm (chunk : MemoryChunk) :
    ExtcallMaxPerm (VolatileStoreSem chunk) := by
  intro ge args m trace result m' hcall b ofs p _ hp
  cases hcall with
  | volatile_store_sem_intro _ _ _ _ _ _ hstore =>
      cases hstore with
      | volatile_store_vol => exact hp
      | volatile_store_nonvol _ _ _ hs => rwa [Mem.perm_store hs] at hp

theorem extcallMallocSem_maxPerm : ExtcallMaxPerm ExtcallMallocSem := by
  intro ge args m trace result mout hcall oldBlock ofs p hvalid hp
  cases hcall with
  | extcall_malloc_sem_intro sz _ mallocMem fresh _ halloc hstore =>
      rw [Mem.perm_store hstore] at hp
      have hmem : mallocMem = (Mem.alloc m (-MemoryChunk.Mptr.size)
          (Ptrofs.unsigned sz)).1 := (congrArg Prod.fst halloc).symm
      have hfresh : fresh = (Mem.alloc m (-MemoryChunk.Mptr.size)
          (Ptrofs.unsigned sz)).2 := (congrArg Prod.snd halloc).symm
      subst mallocMem
      subst fresh
      have hne : oldBlock ≠ m.nextblock := by
        intro heq
        subst oldBlock
        simp [Mem.validBlock] at hvalid
      rwa [Mem.perm_alloc_other m (-MemoryChunk.Mptr.size)
        (Ptrofs.unsigned sz) hne] at hp

theorem extcallFreeSem_maxPerm : ExtcallMaxPerm ExtcallFreeSem := by
  intro ge args m trace result m' hcall b ofs p _ hp
  cases hcall with
  | extcall_free_sem_null => exact hp
  | extcall_free_sem_ptr freed lo sz _ _ _ hfree =>
      by_cases hz : freed = 0
      · subst freed
        rw [freeZeroEqCall hfree] at hp
        exact hp
      · exact Mem.perm_free_inv (Nat.one_le_iff_ne_zero.mpr hz) hfree hp

theorem extcallMemcpySem_maxPerm (sz al : Int) :
    ExtcallMaxPerm (ExtcallMemcpySem sz al) := by
  intro ge args m trace result m' hcall b ofs p _ hp
  cases hcall
  rwa [Mem.perm_storebytes ‹Mem.storebytes _ _ _ _ = some _›] at hp

theorem extcallAnnotSem_maxPerm (text : String) (tys : List Typ) :
    ExtcallMaxPerm (ExtcallAnnotSem text tys) := by
  intro ge args m trace result m' hcall b ofs p _ hp
  cases hcall
  exact hp

theorem extcallAnnotValSem_maxPerm (text : String) (ty : Typ) :
    ExtcallMaxPerm (ExtcallAnnotValSem text ty) := by
  intro ge args m trace result m' hcall b ofs p _ hp
  cases hcall
  exact hp

theorem extcallDebugSem_maxPerm : ExtcallMaxPerm ExtcallDebugSem := by
  intro ge args m trace result m' hcall b ofs p _ hp
  cases hcall
  exact hp

theorem knownBuiltinSem_maxPerm (bf : StandardBuiltin) :
    ExtcallMaxPerm (KnownBuiltinSem bf) := by
  intro ge args m trace result m' hcall b ofs p _ hp
  cases hcall
  exact hp

theorem builtinOrExternalSem_maxPerm (S : ExtSpec) (hS : S.Properties)
    (name : String) (sg : Signature) :
    ExtcallMaxPerm (builtinOrExternalSem S name sg) := by
  unfold builtinOrExternalSem
  split
  · exact knownBuiltinSem_maxPerm _
  · exact hS.externalFunctionsMaxPerm name sg

theorem externalCallMaxPerm (S : ExtSpec) (hS : S.Properties) :
    ∀ ef, ExtcallMaxPerm (externalCall S ef)
  | .EF_external name sg => hS.externalFunctionsMaxPerm name sg
  | .EF_builtin name sg | .EF_runtime name sg =>
      builtinOrExternalSem_maxPerm S hS name sg
  | .EF_vload chunk => volatileLoadSem_maxPerm chunk
  | .EF_vstore chunk => volatileStoreSem_maxPerm chunk
  | .EF_malloc => extcallMallocSem_maxPerm
  | .EF_free => extcallFreeSem_maxPerm
  | .EF_memcpy sz al => extcallMemcpySem_maxPerm sz al
  | .EF_annot _ text tys => extcallAnnotSem_maxPerm text tys
  | .EF_annot_val _ text ty => extcallAnnotValSem_maxPerm text ty
  | .EF_inline_asm text sg _ => hS.inlineAssemblyMaxPerm text sg
  | .EF_debug _ _ _ => extcallDebugSem_maxPerm

end CompCert
