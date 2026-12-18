/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It was written for the port (it
translates no CompCert file).

Copyright (c) 2026 Meta Platforms, Inc. and affiliates.

This file is free software; you can redistribute it and/or modify it under the terms of the
GNU Lesser General Public License as published by the Free Software Foundation, either
version 2.1 of the License, or (at your option) any later version (compcert-port/COPYING.LGPL-2.1 of this package).
It is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY; without even the implied
warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the License for more details.
Written from 2026-09-26 to 2026-10-27 (dates of the history of this file in the development repository).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.MemoryWf
import CompCert.Common.MemoryEmptyStore
import CompCert.Cfrontend.CsemRel
import CompCert.Cfrontend.ClightRel
import CompCert.Cfrontend.CtypesProof

/-!
# Preservation of executable-memory invariants by the C semantics
-/

namespace CompCert

namespace Mem

private theorem pmap_get_set_same {A : Type} {p : Positive} (hp : 1 ≤ p)
    (v : A) (m : PMap A) : PMap.get p (PMap.set p v m) = v := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_same hp]
  simp

private theorem pmap_get_set_ne {A : Type} {p q : Positive} (hne : p ≠ q)
    (v : A) (m : PMap A) : PMap.get p (PMap.set q v m) = PMap.get p m := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_ne hne]

theorem wf_dropPerm {m m' : Mem} (hwf : Wf m) {b : Block} {lo hi : Int}
    {p : Permission} (hpos : 1 ≤ b)
    (hd : Mem.dropPerm m b lo hi p = some m') : Wf m' := by
  unfold Mem.dropPerm at hd
  split at hd
  · rename_i hrange
    cases hd
    refine {
      accessDefault := hwf.accessDefault
      accessMax := ?_
      nextblockNoAccess := ?_
      contentsDefault := hwf.contentsDefault
      nextblockPos := hwf.nextblockPos }
    · intro b' ofs
      by_cases hb : b' = b
      · subst b'
        rw [pmap_get_set_same hpos]
        by_cases hin : lo ≤ ofs && ofs < hi
        · simp [hin, OptionPermOrder, Permission.order]
        · simp only [hin, ↓reduceIte]
          exact hwf.accessMax b ofs
      · rw [pmap_get_set_ne hb]
        exact hwf.accessMax b' ofs
    · intro b' ofs k hv
      change PMap.get b' (PMap.set b _ m.memAccess) ofs k = none
      by_cases hb : b' = b
      · subst b'
        rw [pmap_get_set_same hpos]
        by_cases hin : lo ≤ ofs && ofs < hi
        · change Mem.validBlock m b = false at hv
          have hbounds : lo ≤ ofs ∧ ofs < hi := by
            simpa only [Bool.and_eq_true, decide_eq_true_eq] using hin
          have hp := Mem.rangePerm_first (show lo < hi by omega) hrange
          have hn := hwf.nextblockNoAccess b lo .Cur hv
          unfold Mem.perm at hp
          rw [hn] at hp
          contradiction
        · simp only [hin, ↓reduceIte]
          exact hwf.nextblockNoAccess b ofs k hv
      · rw [pmap_get_set_ne hb]
        exact hwf.nextblockNoAccess b' ofs k hv
  · contradiction

theorem wf_freeList {m m' : Mem} (hwf : Wf m)
    {blocks : List (Block × Int × Int)}
    (hpos : ∀ x ∈ blocks, 1 ≤ x.1)
    (hf : Mem.freeList m blocks = some m') : Wf m' := by
  induction blocks generalizing m with
  | nil => simp only [Mem.freeList] at hf; cases hf; exact hwf
  | cons x xs ih =>
      rcases x with ⟨b, lo, hi⟩
      simp only [Mem.freeList] at hf
      cases hfree : Mem.free m b lo hi with
      | none => simp [hfree] at hf
      | some m₁ =>
          rw [hfree] at hf
          have hbpos : 1 ≤ b := hpos (b, lo, hi) (by simp)
          exact ih (wf_free hwf hbpos hfree)
            (by intro x hx; exact hpos x (by simp [hx])) hf

theorem wf_storeZeros {m m' : Mem} (hwf : Wf m) {b : Block} (hpos : 1 ≤ b)
    {p n : Int} (hs : Genv.storeZeros m b p n = some m') : Wf m' := by
  unfold Genv.storeZeros at hs
  split at hs
  · cases hs; exact hwf
  · rename_i hn
    cases hstore : Mem.store .Mint8unsigned m b p (.Vint 0) with
    | none => rw [hstore] at hs; contradiction
    | some m₁ =>
        rw [hstore] at hs
        exact wf_storeZeros (wf_store hwf hpos hstore) hpos hs
termination_by n.toNat
decreasing_by omega

theorem wf_storeInitData {F V : Type} {ge : Genv F V} {m m' : Mem}
    (hwf : Wf m) {b : Block} (hpos : 1 ≤ b) {p : Int} {id : InitData}
    (hs : Genv.storeInitData ge m b p id = some m') : Wf m' := by
  cases id with
  | Init_int8 | Init_int16 | Init_int32 | Init_int64 | Init_float32 | Init_float64 =>
      exact wf_store hwf hpos hs
  | Init_addrof symb ofs =>
      simp only [Genv.storeInitData] at hs
      split at hs <;> try contradiction
      exact wf_store hwf hpos hs
  | Init_space => simp only [Genv.storeInitData, Option.some.injEq] at hs; subst m'; exact hwf

theorem wf_storeInitDataList {F V : Type} {ge : Genv F V} {m m' : Mem}
    (hwf : Wf m) {b : Block} (hpos : 1 ≤ b) {p : Int} {ids : List InitData}
    (hs : Genv.storeInitDataList ge m b p ids = some m') : Wf m' := by
  induction ids generalizing m p with
  | nil => simp only [Genv.storeInitDataList, Option.some.injEq] at hs; subst m'; exact hwf
  | cons id ids ih =>
      simp only [Genv.storeInitDataList] at hs
      cases hstore : Genv.storeInitData ge m b p id with
      | none => simp [hstore] at hs
      | some m₁ =>
          rw [hstore] at hs
          exact ih (wf_storeInitData hwf hpos hstore) hs

theorem wf_allocGlobal {F V : Type} {ge : Genv F V} {m m' : Mem}
    (hwf : Wf m) {idg : Ident × Globdef F V}
    (ha : Genv.allocGlobal ge m idg = some m') : Wf m' := by
  rcases idg with ⟨id, gd⟩
  cases gd with
  | Gfun fn =>
      simp only [Genv.allocGlobal] at ha
      exact wf_dropPerm (wf_alloc m hwf 0 1) hwf.nextblockPos ha
  | Gvar gv =>
      simp only [Genv.allocGlobal] at ha
      cases hz : Genv.storeZeros (Mem.alloc m 0 (InitData.listSize gv.gvarInit)).1
          (Mem.alloc m 0 (InitData.listSize gv.gvarInit)).2 0 (InitData.listSize gv.gvarInit) with
      | none => rw [hz] at ha; contradiction
      | some m₂ =>
          simp only [hz] at ha
          cases hi : Genv.storeInitDataList ge m₂
              (Mem.alloc m 0 (InitData.listSize gv.gvarInit)).2 0 gv.gvarInit with
          | none => rw [hi] at ha; contradiction
          | some m₃ =>
              rw [hi] at ha
              have hw₁ := wf_alloc m hwf 0 (InitData.listSize gv.gvarInit)
              have hb : 1 ≤ (Mem.alloc m 0 (InitData.listSize gv.gvarInit)).2 := hwf.nextblockPos
              have hw₂ := wf_storeZeros hw₁ hb hz
              have hw₃ := wf_storeInitDataList hw₂ hb hi
              exact wf_dropPerm hw₃ hb ha

theorem wf_allocGlobals {F V : Type} {ge : Genv F V} {m m' : Mem}
    (hwf : Wf m) {defs : List (Ident × Globdef F V)}
    (ha : Genv.allocGlobals ge m defs = some m') : Wf m' := by
  induction defs generalizing m with
  | nil => simp only [Genv.allocGlobals, Option.some.injEq] at ha; subst m'; exact hwf
  | cons gd defs ih =>
      simp only [Genv.allocGlobals] at ha
      cases hg : Genv.allocGlobal ge m gd with
      | none => simp [hg] at ha
      | some m₁ => rw [hg] at ha; exact ih (wf_allocGlobal hwf hg) ha

theorem wf_initMem {F V : Type} (p : Program F V) {m : Mem}
    (hinit : Genv.initMem p = some m) : Wf m := by
  exact wf_allocGlobals wf_empty hinit

end Mem

namespace ExtSpec

/-- The only semantic assumption: abstract and builtin external calls preserve
    the erased memory invariants. -/
def PreservesWf (S : ExtSpec) : Prop :=
  ∀ ef ge vargs m t vres m', externalCall S ef ge vargs m t vres m' →
    Mem.Wf m → Mem.Wf m'

end ExtSpec

namespace Mem

private theorem getN_length (n : Nat) (p : Int) (c : ZMap Memval) :
    (Mem.getN n p c).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [Mem.getN, ih]

theorem loadbytes_length {m : Mem} {b : Block} {ofs n : Int} {bytes : List Memval}
    (hl : Mem.loadbytes m b ofs n = some bytes) : bytes.length = n.toNat := by
  unfold Mem.loadbytes at hl
  split at hl <;> try contradiction
  injection hl with heq
  rw [← heq]
  exact getN_length _ _ _

theorem wf_store_of_success {m m' : Mem} (hwf : Wf m) {chunk : MemoryChunk}
    {b : Block} {ofs : Int} {v : Val} (hs : Mem.store chunk m b ofs v = some m') : Wf m' := by
  have hcheck := hs
  unfold Mem.store at hcheck
  split at hcheck
  · rename_i hva
    have hr := (show Mem.validAccess m chunk b ofs .Writable = true from hva)
    simp only [Mem.validAccess, Bool.and_eq_true] at hr
    have hsize : 0 < chunk.size := by cases chunk <;> decide
    have hp := Mem.rangePerm_first (show ofs < ofs + chunk.size by omega) hr.1
    exact wf_store hwf (hwf.block_pos_of_perm hp) hs
  · contradiction

theorem wf_storev_of_success {m m' : Mem} (hwf : Wf m) {chunk : MemoryChunk}
    {addr v : Val} (hs : Mem.storev chunk m addr v = some m') : Wf m' := by
  cases addr with
  | Vptr b ofs => exact wf_store_of_success hwf hs
  | Vundef | Vint _ | Vlong _ | Vfloat _ | Vsingle _ => simp [Mem.storev] at hs

theorem wf_storebytes_of_nonempty {m m' : Mem} (hwf : Wf m) {b : Block}
    {ofs : Int} {bytes : List Memval} (hne : bytes ≠ [])
    (hs : Mem.storebytes m b ofs bytes = some m') : Wf m' := by
  have hcheck := hs
  unfold Mem.storebytes at hcheck
  split at hcheck
  · rename_i hr
    have hlen : 0 < bytes.length := List.length_pos_iff.2 hne
    have hp := Mem.rangePerm_first (show ofs < ofs + (bytes.length : Int) by omega) hr
    exact wf_storebytes hwf (hwf.block_pos_of_perm hp) hs
  · contradiction

end Mem


theorem storeBitfield_wf {ty sz sg pos width m addr v m' out}
    (hwf : Mem.Wf m) (h : StoreBitfield ty sz sg pos width m addr v m' out) :
    Mem.Wf m' := by
  cases h with
  | store_bitfield_intro => exact Mem.wf_storev_of_success hwf ‹Mem.storev _ _ _ _ = some _›

theorem volatileStore_wf {ge chunk m b ofs v t m'} (hwf : Mem.Wf m)
    (h : VolatileStore ge chunk m b ofs v t m') : Mem.Wf m' := by
  cases h with
  | volatile_store_vol => exact hwf
  | volatile_store_nonvol => exact Mem.wf_store_of_success hwf ‹Mem.store _ _ _ _ _ = some _›

/-- The composite-environment hypothesis is no longer used (a zero-size copy
stores the empty byte list, which preserves `Mem.Wf` at any block); it is kept
so that the statement is unchanged. -/
theorem assignLoc_wf {ge ty m b ofs bf v t m' out}
    (_hcenv : ge.genvCenv.Wf) (hwf : Mem.Wf m)
    (h : AssignLoc ge ty m b ofs bf v t m' out) : Mem.Wf m' := by
  cases h with
  | assign_loc_value => exact Mem.wf_storev_of_success hwf ‹Mem.storev _ _ _ _ = some _›
  | assign_loc_volatile v chunk t m' _ _ hvol => exact volatileStore_wf hwf hvol
  | assign_loc_copy b' ofs' bytes m' hmode _ _ _ hload hstore =>
      exact Mem.wf_storebytes_any hwf hstore
  | assign_loc_bitfield => exact storeBitfield_wf hwf ‹StoreBitfield _ _ _ _ _ _ _ _ _ _›

/-- As `assignLoc_wf`, the composite-environment hypothesis is unused. -/
theorem ClightRel.assignLoc_wf {ce ty m b ofs bf v m'}
    (_hcenv : ce.Wf) (hwf : Mem.Wf m)
    (h : ClightRel.AssignLoc ce ty m b ofs bf v m') : Mem.Wf m' := by
  cases h with
  | assign_loc_value => exact Mem.wf_storev_of_success hwf ‹Mem.storev _ _ _ _ = some _›
  | assign_loc_copy b' ofs' bytes m' hmode _ _ _ hload hstore =>
      exact Mem.wf_storebytes_any hwf hstore
  | assign_loc_bitfield => exact storeBitfield_wf hwf ‹StoreBitfield _ _ _ _ _ _ _ _ _ _›

theorem allocVariables_wf {ge e m vars e' m'} (hwf : Mem.Wf m)
    (h : AllocVariables ge e m vars e' m') : Mem.Wf m' := by
  induction h with
  | alloc_variables_nil => exact hwf
  | alloc_variables_cons e m id ty vars m₁ b₁ m₂ e₂ halloc _ ih =>
      have heq : m₁ = (Mem.alloc m 0 (sizeof ge.genvCenv ty)).1 := congrArg Prod.fst halloc.symm
      subst m₁
      exact ih (Mem.wf_alloc m hwf 0 (sizeof ge.genvCenv ty))

theorem ClightRel.allocVariables_wf {ge e m vars e' m'} (hwf : Mem.Wf m)
    (h : ClightRel.AllocVariables ge e m vars e' m') : Mem.Wf m' := by
  induction h with
  | alloc_variables_nil => exact hwf
  | alloc_variables_cons e m id ty vars m₁ b₁ m₂ e₂ halloc _ ih =>
      have heq : m₁ = (Mem.alloc m 0 (sizeof ge.genvCenv ty)).1 := congrArg Prod.fst halloc.symm
      subst m₁
      exact ih (Mem.wf_alloc m hwf 0 (sizeof ge.genvCenv ty))

theorem bindParameters_wf {ge e m params args m'}
    (hcenv : ge.genvCenv.Wf) (hwf : Mem.Wf m)
    (h : BindParameters ge e m params args m') : Mem.Wf m' := by
  induction h with
  | bind_parameters_nil => exact hwf
  | bind_parameters_cons m id ty params v₁ vl v₁' b m₁ m₂ _ hassign _ ih =>
      exact ih (assignLoc_wf hcenv hwf hassign)

theorem ClightRel.bindParameters_wf {ge e m params args m'}
    (hcenv : ge.genvCenv.Wf) (hwf : Mem.Wf m)
    (h : ClightRel.BindParameters ge e m params args m') : Mem.Wf m' := by
  induction h with
  | bind_parameters_nil => exact hwf
  | bind_parameters_cons m id ty params v₁ vl b m₁ m₂ _ hassign _ ih =>
      exact ih (ClightRel.assignLoc_wf hcenv hwf hassign)

def FreeListPreservesWf : Prop :=
  ∀ (m : Mem) (blocks : List (Block × Int × Int)) (m' : Mem),
    Mem.Wf m → Mem.freeList m blocks = some m' → Mem.Wf m'

theorem freeListPreservesWf_of_positive
    (hpos : ∀ (blocks : List (Block × Int × Int)) (x : Block × Int × Int),
      x ∈ blocks → 1 ≤ x.1) : FreeListPreservesWf := by
  intro m blocks m' hwf hf
  exact Mem.wf_freeList hwf (hpos blocks) hf

def CStateMemWf : CState → Prop
  | .State _ _ _ _ m | .ExprState _ _ _ _ m | .Callstate _ _ _ m
  | .Returnstate _ _ m => Mem.Wf m
  | .Stuckstate => True

def ClightRel.StateMemWf : ClightRel.State → Prop
  | .State _ _ _ _ _ m | .Callstate _ _ _ m | .Returnstate _ _ m => Mem.Wf m

theorem lred_wf {ge e a m a' m'} (hwf : Mem.Wf m)
    (h : Lred ge e a m a' m') : Mem.Wf m' := by
  cases h <;> exact hwf

theorem rred_wf {S ge a m t a' m'} (hcenv : ge.genvCenv.Wf)
    (hS : S.PreservesWf) (hwf : Mem.Wf m)
    (h : Rred S ge a m t a' m') : Mem.Wf m' := by
  cases h <;> try exact hwf
  · exact assignLoc_wf hcenv hwf ‹AssignLoc _ _ _ _ _ _ _ _ _ _›
  · exact hS _ _ _ _ _ _ _ ‹externalCall _ _ _ _ _ _ _ _› hwf

theorem estep_wf {S ge st t st'} (hcenv : ge.genvCenv.Wf)
    (hS : S.PreservesWf) (hwf : CStateMemWf st)
    (h : Estep S ge st t st') : CStateMemWf st' := by
  cases h with
  | step_lred => exact lred_wf hwf ‹Lred _ _ _ _ _ _›
  | step_rred => exact rred_wf hcenv hS hwf ‹Rred _ _ _ _ _ _ _›
  | step_call => exact hwf
  | step_stuck => trivial

theorem sstep_wf {S ge st t st'} (hcenv : ge.genvCenv.Wf)
    (hS : S.PreservesWf) (hfree : FreeListPreservesWf)
    (hwf : CStateMemWf st) (h : Sstep S ge st t st') : CStateMemWf st' := by
  cases h <;> try exact hwf
  · exact hfree _ _ _ hwf ‹Mem.freeList _ _ = some _›
  · exact hfree _ _ _ hwf ‹Mem.freeList _ _ = some _›
  · exact hfree _ _ _ hwf ‹Mem.freeList _ _ = some _›
  · exact bindParameters_wf hcenv
      (allocVariables_wf hwf ‹AllocVariables _ _ _ _ _ _›)
      ‹BindParameters _ _ _ _ _ _›
  · exact hS _ _ _ _ _ _ _ ‹externalCall _ _ _ _ _ _ _ _› hwf

theorem csem_step_wf {S ge st t st'} (hcenv : ge.genvCenv.Wf)
    (hS : S.PreservesWf) (hfree : FreeListPreservesWf)
    (hwf : CStateMemWf st) (h : Step S ge st t st') : CStateMemWf st' := by
  rcases h with h | h
  · exact estep_wf hcenv hS hwf h
  · exact sstep_wf hcenv hS hfree hwf h

theorem csem_initialState_wf {p : CsyntaxProgram} {st : CState}
    (h : InitialState p st) : CStateMemWf st := by
  cases h
  exact Mem.wf_initMem _ ‹Genv.initMem _ = some _›

def FunctionEntryPreservesWf (ge : ClightRel.GlobalEnv)
    (entry : ClightRel.FunctionEntry) : Prop :=
  ∀ f args m e le m', entry ge f args m e le m' → Mem.Wf m → Mem.Wf m'

theorem functionEntry1_preservesWf {ge : ClightRel.GlobalEnv}
    (hcenv : ge.genvCenv.Wf) :
    FunctionEntryPreservesWf ge ClightRel.FunctionEntry1 := by
  intro f args m e le m' h hwf
  cases h with
  | function_entry1_intro m₁ _ halloc hbind _ =>
      exact ClightRel.bindParameters_wf hcenv
        (ClightRel.allocVariables_wf hwf halloc) hbind

theorem functionEntry2_preservesWf {ge : ClightRel.GlobalEnv} :
    FunctionEntryPreservesWf ge ClightRel.FunctionEntry2 := by
  intro f args m e le m' h hwf
  cases h with
  | function_entry2_intro _ _ _ halloc _ =>
      exact ClightRel.allocVariables_wf hwf halloc

theorem ClightRel.step_wf {S ge entry st t st'} (hcenv : ge.genvCenv.Wf)
    (hS : S.PreservesWf) (hfree : FreeListPreservesWf)
    (hentry : FunctionEntryPreservesWf ge entry)
    (hwf : ClightRel.StateMemWf st)
    (h : ClightRel.Step S ge entry st t st') : ClightRel.StateMemWf st' := by
  cases h <;> try exact hwf
  · exact ClightRel.assignLoc_wf hcenv hwf ‹ClightRel.AssignLoc _ _ _ _ _ _ _ _›
  · exact hS _ _ _ _ _ _ _ ‹externalCall _ _ _ _ _ _ _ _› hwf
  · exact hfree _ _ _ hwf ‹Mem.freeList _ _ = some _›
  · exact hfree _ _ _ hwf ‹Mem.freeList _ _ = some _›
  · exact hfree _ _ _ hwf ‹Mem.freeList _ _ = some _›
  · exact hentry _ _ _ _ _ _ ‹entry _ _ _ _ _ _ _› hwf
  · exact hS _ _ _ _ _ _ _ ‹externalCall _ _ _ _ _ _ _ _› hwf

theorem ClightRel.step1_wf {S ge st t st'} (hcenv : ge.genvCenv.Wf)
    (hS : S.PreservesWf) (hfree : FreeListPreservesWf)
    (hwf : ClightRel.StateMemWf st)
    (h : ClightRel.Step1 S ge st t st') : ClightRel.StateMemWf st' :=
  ClightRel.step_wf hcenv hS hfree (functionEntry1_preservesWf hcenv) hwf h

theorem ClightRel.step2_wf {S ge st t st'} (hcenv : ge.genvCenv.Wf)
    (hS : S.PreservesWf) (hfree : FreeListPreservesWf)
    (hwf : ClightRel.StateMemWf st)
    (h : ClightRel.Step2 S ge st t st') : ClightRel.StateMemWf st' :=
  ClightRel.step_wf hcenv hS hfree functionEntry2_preservesWf hwf h

theorem ClightRel.initialState_wf {p : Clight.Program} {st : ClightRel.State}
    (h : ClightRel.InitialState p st) : ClightRel.StateMemWf st := by
  cases h
  exact Mem.wf_initMem _ ‹Genv.initMem _ = some _›

end CompCert
