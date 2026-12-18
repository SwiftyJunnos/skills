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
import CompCert.Common.EventsRelProof
import CompCert.Common.MemoryInjectWfProof
import CompCert.Cfrontend.MemorySemanticsWf

/-! External-call injection obligations with explicit memory well-formedness. -/

namespace CompCert

private theorem ptreeSetZero {A : Type} (v : A) (m : PTree A) :
    PTree.set 0 v m = m := by
  rw [PTree.set.eq_def]
  simp

/-- Injection obligations (`ec_mem_inject`, in its faithful Wf form) for the
built-ins whose proofs live in `EventsBuiltinMemoryProof` and
`EventsBuiltinPureProof` (`builtinExternalInjectWf`).  Annotation and debug
calls are discharged in this module. -/
structure BuiltinExternalInjectWf where
  knownBuiltin : ∀ bf, ExtcallInjectWf (KnownBuiltinSem bf)
  volatileLoad : ∀ chunk, ExtcallInjectWf (VolatileLoadSem chunk)
  volatileStore : ∀ chunk, ExtcallInjectWf (VolatileStoreSem chunk)
  malloc : ExtcallInjectWf ExtcallMallocSem
  free : ExtcallInjectWf ExtcallFreeSem
  memcpy : ∀ sz al, ExtcallInjectWf (ExtcallMemcpySem sz al)

private theorem injectSeparated_refl_wf (f : MemInj) (m₁ m₂ : Mem) :
    Mem.InjectSeparated f f m₁ m₂ := by
  intro b₁ b₂ delta hn hm
  rw [hn] at hm
  contradiction

private theorem rangePerm_cur_max_wf {m : Mem} (hwf : Mem.Wf m)
    {b : Block} (lo hi : Int) (p : Permission)
    (hr : Mem.rangePerm m b lo hi .Cur p = true) :
    Mem.rangePerm m b lo hi .Max p = true := by
  rw [Mem.rangePerm] at hr ⊢
  split at hr
  · rename_i hlt
    split
    · simp only [Bool.and_eq_true] at hr ⊢
      exact ⟨hwf.cur_perm_implies_max hr.1,
        rangePerm_cur_max_wf hwf (lo + 1) hi p hr.2⟩
    · rename_i hn; omega
  · rename_i hn
    split
    · rename_i hlt; omega
    · rfl
termination_by (hi - lo).toNat
decreasing_by omega

theorem volatileLoadSem_inject_wf (chunk : MemoryChunk) :
    ExtcallInjectWf (VolatileLoadSem chunk) := by
  intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂
    hs hcall hm hargs hwf₁ hwf₁'
  cases hcall with
  | volatile_load_sem_intro b₁ ofs₁ _ _ _ hload =>
      cases hargs with
      | cons hp htail =>
          cases htail
          cases hp with
          | ptr _ _ b₂ ofs₂ delta hmap hoff =>
              have hptr : Val.Inject f (.Vptr b₁ ofs₁) (.Vptr b₂ ofs₂) :=
                .ptr b₁ ofs₁ b₂ ofs₂ delta hmap hoff
              have hmax : ge₁.blockIsVolatile b₁ = false →
                  Mem.rangePerm m₁ b₁ (Ptrofs.unsigned ofs₁)
                    (Ptrofs.unsigned ofs₁ + chunk.size) .Max .Readable = true := by
                intro hnon
                cases hload with
                | volatile_load_vol _ _ _ hvol _ _ => rw [hvol] at hnon; contradiction
                | volatile_load_nonvol v _ hmem =>
                    unfold Mem.load at hmem
                    split at hmem
                    · rename_i hva
                      simp only [Mem.validAccess, Bool.and_eq_true] at hva
                      exact rangePerm_cur_max_wf hwf₁ _ _ _ hva.1
                    · contradiction
              obtain ⟨v₂, hload₂, hv₂⟩ := volatileLoad_inject hs hload hptr hm hmax
              refine ⟨f, v₂, m₁', ?_, hv₂, hm, ?_, ?_, MemInj.incr_refl f,
                injectSeparated_refl_wf f m₁ m₁', hwf₁, hwf₁'⟩
              · exact .volatile_load_sem_intro b₂ ofs₂ m₁' t v₂ hload₂
              · exact Mem.unchangedOn_refl _ _
              · exact Mem.unchangedOn_refl _ _

/-! ## Preservation of well-formed memories -/

theorem volatileLoadSem_preservesWf (chunk : MemoryChunk) :
    ExtcallPreservesWf (VolatileLoadSem chunk) := by
  intro ge args m t res m' hcall hwf
  cases hcall
  exact hwf

theorem volatileStoreSem_preservesWf (chunk : MemoryChunk) :
    ExtcallPreservesWf (VolatileStoreSem chunk) := by
  intro ge args m t res m' hcall hwf
  cases hcall with
  | volatile_store_sem_intro b ofs m v t m' hstore =>
      exact volatileStore_wf hwf hstore

theorem extcallMallocSem_preservesWf : ExtcallPreservesWf ExtcallMallocSem := by
  intro ge args m t res m'' hcall hwf
  cases hcall with
  | extcall_malloc_sem_intro sz m m' b m'' halloc hstore =>
      have hm' : m' = (Mem.alloc m (-MemoryChunk.Mptr.size)
          (Ptrofs.unsigned sz)).1 := congrArg Prod.fst halloc.symm
      have hb : b = (Mem.alloc m (-MemoryChunk.Mptr.size)
          (Ptrofs.unsigned sz)).2 := congrArg Prod.snd halloc.symm
      subst m'
      subst b
      exact Mem.wf_store_of_success
        (Mem.wf_alloc m hwf (-MemoryChunk.Mptr.size) (Ptrofs.unsigned sz)) hstore

theorem extcallFreeSem_preservesWf : ExtcallPreservesWf ExtcallFreeSem := by
  intro ge args m t res m' hcall hwf
  cases hcall with
  | extcall_free_sem_ptr b lo sz m m' hload hfree =>
      by_cases hb : b = 0
      · subst b
        unfold Mem.free at hfree
        split at hfree
        · unfold Mem.uncheckedFree at hfree
          simp only [PMap.set, ptreeSetZero] at hfree
          cases hfree
          exact hwf
        · contradiction
      · exact Mem.wf_free hwf (Nat.one_le_iff_ne_zero.mpr hb) hfree
  | extcall_free_sem_null => exact hwf

theorem extcallMemcpySem_preservesWf (sz al : Int) :
    ExtcallPreservesWf (ExtcallMemcpySem sz al) := by
  intro ge args m t res m' hcall hwf
  cases hcall with
  | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' hal hsz hdiv
      hsrcAlign hdstAlign hdisj hload hstore =>
      by_cases hb : bdst = 0
      · subst bdst
        cases bytes with
        | nil =>
          unfold Mem.storebytes at hstore
          split at hstore
          · simp only [Mem.setN, PMap.set, ptreeSetZero] at hstore
            cases hstore
            exact hwf
          · contradiction
        | cons byte bytes =>
          have hcheck := hstore
          unfold Mem.storebytes at hcheck
          split at hcheck
          · rename_i hr
            have hp := Mem.rangePerm_first
              (show Ptrofs.unsigned odst <
                  Ptrofs.unsigned odst + ((byte :: bytes).length : Int) by
                apply Int.lt_add_of_pos_right
                rw [Int.natCast_pos]
                simp) hr
            unfold Mem.perm at hp
            simp [PMap.get, PTree.get_zero, hwf.accessDefault, permOrder'] at hp
          · contradiction
      · exact Mem.wf_storebytes hwf (Nat.one_le_iff_ne_zero.mpr hb) hstore

theorem extcallAnnotSem_preservesWf (text : String) (tys : List Typ) :
    ExtcallPreservesWf (ExtcallAnnotSem text tys) := by
  intro ge args m t res m' hcall hwf
  cases hcall
  exact hwf

theorem extcallAnnotValSem_preservesWf (text : String) (ty : Typ) :
    ExtcallPreservesWf (ExtcallAnnotValSem text ty) := by
  intro ge args m t res m' hcall hwf
  cases hcall
  exact hwf

theorem extcallDebugSem_preservesWf : ExtcallPreservesWf ExtcallDebugSem := by
  intro ge args m t res m' hcall hwf
  cases hcall
  exact hwf

theorem knownBuiltinSem_preservesWf (bf : StandardBuiltin) :
    ExtcallPreservesWf (KnownBuiltinSem bf) := by
  intro ge args m t res m' hcall hwf
  cases hcall
  exact hwf

theorem builtinOrExternalSem_preservesWf (S : ExtSpec) (hS : S.Properties)
    (name : String) (sg : Signature) :
    ExtcallPreservesWf (builtinOrExternalSem S name sg) := by
  unfold builtinOrExternalSem
  split
  · exact knownBuiltinSem_preservesWf _
  · exact hS.externalFunctionsPreservesWf name sg

/-- Every external call preserves `Mem.Wf`; only truly external functions and
inline assembly rely on the corresponding fields of `ExtSpec.Properties`. -/
theorem externalCall_preservesWf (S : ExtSpec) (hS : S.Properties)
    (ef : ExternalFunction) : ExtcallPreservesWf (externalCall S ef) := by
  cases ef with
  | EF_external name sg => exact hS.externalFunctionsPreservesWf name sg
  | EF_builtin name sg | EF_runtime name sg =>
      exact builtinOrExternalSem_preservesWf S hS name sg
  | EF_vload chunk => exact volatileLoadSem_preservesWf chunk
  | EF_vstore chunk => exact volatileStoreSem_preservesWf chunk
  | EF_malloc => exact extcallMallocSem_preservesWf
  | EF_free => exact extcallFreeSem_preservesWf
  | EF_memcpy sz al => exact extcallMemcpySem_preservesWf sz al
  | EF_annot _ text tys => exact extcallAnnotSem_preservesWf text tys
  | EF_annot_val _ text ty => exact extcallAnnotValSem_preservesWf text ty
  | EF_inline_asm text sg _ => exact hS.inlineAssemblyPreservesWf text sg
  | EF_debug => exact extcallDebugSem_preservesWf

theorem ExtSpec.Properties.preservesWf {S : ExtSpec} (hS : S.Properties) :
    S.PreservesWf := by
  intro ef
  exact externalCall_preservesWf S hS ef

theorem builtinOrExternalSem_inject_wf (S : ExtSpec) (hS : S.Properties)
    (hB : BuiltinExternalInjectWf) (name : String) (sg : Signature) :
    ExtcallInjectWf (builtinOrExternalSem S name sg) := by
  unfold builtinOrExternalSem
  split
  · exact hB.knownBuiltin _
  · exact hS.externalFunctionsInject name sg

/-- Wf-aware external-call injection, including well-formedness of both result
memories in addition to the ordinary injection conclusion. -/
theorem externalCall_inject_wf_of_wf (S : ExtSpec) (hS : S.Properties)
    (hB : BuiltinExternalInjectWf) (ef : ExternalFunction) :
    ExtcallInjectWf (externalCall S ef) := by
  cases ef with
  | EF_external name sg => exact hS.externalFunctionsInject name sg
  | EF_builtin name sg | EF_runtime name sg =>
      exact builtinOrExternalSem_inject_wf S hS hB name sg
  | EF_vload chunk => exact hB.volatileLoad chunk
  | EF_vstore chunk => exact hB.volatileStore chunk
  | EF_malloc => exact hB.malloc
  | EF_free => exact hB.free
  | EF_memcpy sz al => exact hB.memcpy sz al
  | EF_annot _ text tys =>
      exact extcallInjectWf_of_inject _ (extcallAnnotSem_inject text tys)
        (extcallAnnotSem_preservesWf text tys)
  | EF_annot_val _ text ty =>
      exact extcallInjectWf_of_inject _ (extcallAnnotValSem_inject text ty)
        (extcallAnnotValSem_preservesWf text ty)
  | EF_inline_asm text sg _ => exact hS.inlineAssemblyInject text sg
  | EF_debug =>
      exact extcallInjectWf_of_inject _ extcallDebugSem_inject
        extcallDebugSem_preservesWf

end CompCert
