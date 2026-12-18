/-
SPDX-License-Identifier: LGPL-2.1-or-later
Copyright (c) 2026 Meta Platforms, Inc. and affiliates (translation and modifications).
This file is part of the verifier of this package. It translates into Lean 4 statements and proofs of
`common/Globalenvs.v` of CompCert 3.17, over the Lean 4 port of CompCert 3.17 in compcert-port/ of this package.

Original notice of CompCert 3.17 `common/Globalenvs.v`, verbatim:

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

MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file was written for the verifier of
the development repository of this package by translating statements and proofs of the files above from
Coq into Lean 4 and modifying them (adapted to Lean 4 and to the Lean port of CompCert of this package,
with definitions and proofs added or changed for the verifier); changes made
from 2026-10-20 to 2026-11-06 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.MemorySemanticsWf
import CompCert.Common.MemoryProof

/-!
# Fast decision of initial-memory existence

`Genv.initMem p` allocates every global of `p`, fills each variable with zeros and then with its
initializers, and drops the permissions.  Deciding whether it succeeds by running it costs the
construction of the whole initial memory.  `initMemOk p` decides the same question by a scan of the
initializers only: alignment of each `Init_*` datum at its offset, and a defined symbol for each
`Init_addrof`.  `initMem_isSome_eq` states that the two agree on every program.

The checkers `initDataOk`, `initListOk` and `initMemOk` are trusted (through
`VerifierWF.checkInitialState`).  Track csd-initchk (2026-11-06) wrote them from the definitions of
`Globalenvs.v` (`init_data_alignment`, `init_data_list_aligned`, the symbol test of
`store_init_data`), with their former names and types; `Testing/InitMemFastEquivCheck` proves each
equal to the former text.

Provenance: the proof follows CompCert 3.17's `common/Globalenvs.v` (LGPL part of CompCert), whose
statements it ports to the port's executable memory model:
- `isSome → initMemOk` follows `store_init_data_aligned`, `store_init_data_list_aligned`,
  `store_init_data_list_free_idents` and `init_mem_inversion`;
- `initMemOk → isSome` follows `store_zeros_exists`, `store_init_data_exists`,
  `store_init_data_list_exists`, `alloc_global_exists` and `init_mem_exists`.
It uses the port's `Common/Globalenvs.lean` and `Common/Memory.lean` definitions, the lemma
`perm_store` of `Common/MemoryProof.lean`, and `Mem.Wf` (`Common/MemoryWf.lean`,
`Cfrontend/MemorySemanticsWf.lean`) for the positivity of the next block.
-/

namespace SafeCompCert.InitMemFast

open CompCert

/-! ## The checkers

`Genv.initMem p` fails exactly when one of the two conditions of CompCert's `init_mem_inversion`
(`Globalenvs.v`) is violated by a global variable of `p`: every datum of its initializer is aligned
at its offset (`init_data_list_aligned`), and every `Init_addrof` names a symbol bound in the global
environment (`store_init_data_list_free_idents`).  The checkers below test these conditions on the
initializers alone. -/

/-- CompCert's `init_data_alignment` (`Globalenvs.v`): the divisor that the offset of a datum must
    have.  It is the `align_chunk` of the chunk that `store_init_data` writes, and `1` for
    `Init_space`, which writes nothing. -/
def initDataAlignment : InitData → Int
  | .Init_int8 _ | .Init_space _ => 1
  | .Init_int16 _ => 2
  | .Init_int32 _ | .Init_float32 _ | .Init_float64 _ => 4
  | .Init_int64 _ => 8
  | .Init_addrof _ _ => if Archi.ptr64 then 8 else 4

section Checkers

variable {F V : Type} (ge : Genv F V)

/-- The symbol test of `store_init_data`: an `Init_addrof` needs its symbol bound in `ge`; the
    other data name no symbol. -/
def symbolBound : InitData → Bool
  | .Init_addrof id _ =>
      match Genv.findSymbol ge id with
      | some _ => true
      | none => false
  | _ => true

/-- `store_init_data ge m b p d` succeeds (on a writable range) iff `initDataOk ge p d`: the symbol
    test, and `Z.divide (init_data_alignment d) p` decided by `zdivides`. -/
def initDataOk (p : Int) : InitData → Bool :=
  fun d => symbolBound ge d && zdivides (initDataAlignment d) p

/-- `initDataOk` for each datum of a list laid out from offset `p`: the offset of a datum is `p` plus
    the sizes of the data before it.  A right fold that builds a function of the offset reached so
    far; `Init_space n` costs one step, whatever `n`. -/
def initListOk : Int → List InitData → Bool :=
  fun p ds => ds.foldr (fun d rest ofs => initDataOk ge ofs d && rest (ofs + d.size)) (fun _ => true) p

end Checkers

/-- `Genv.initMem p` succeeds iff the initializer list of every global variable of `p` passes
    `initListOk` from offset `0` in `Genv.globalenv p` (a function needs no check). -/
def initMemOk {F V : Type} (p : Program F V) : Bool :=
  let ge := Genv.globalenv p
  let inits := p.progDefs.filterMap fun (_, g) =>
    match g with
    | .Gvar gv => some gv.gvarInit
    | .Gfun _ => none
  inits.all (initListOk ge 0)

/-- Every offset is a multiple of `1`. -/
private theorem zdivides_one (p : Int) : zdivides 1 p = true := by
  simp [zdivides, zmod, Int.fmod_one]

private theorem initListOk_cons {F V : Type} (ge : Genv F V) (p : Int) (d : InitData)
    (ds : List InitData) :
    initListOk ge p (d :: ds) = (initDataOk ge p d && initListOk ge (p + d.size) ds) := rfl

/-! ## Arithmetic of initializer sizes -/

private theorem initData_size_nonneg (d : InitData) : 0 ≤ d.size := by
  cases d <;> simp [InitData.size, Archi.ptr64] <;> omega

private theorem foldl_size_shift (a : Int) (ds : List InitData) :
    ds.foldl (fun acc i => acc + i.size) a = a + ds.foldl (fun acc i => acc + i.size) 0 := by
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih =>
      simp only [List.foldl_cons]
      rw [ih (a + d.size), ih (0 + d.size)]
      omega

private theorem listSize_cons (d : InitData) (ds : List InitData) :
    InitData.listSize (d :: ds) = d.size + InitData.listSize ds := by
  simp only [InitData.listSize, List.foldl_cons]
  rw [foldl_size_shift]
  omega

private theorem listSize_nonneg (ds : List InitData) : 0 ≤ InitData.listSize ds := by
  induction ds with
  | nil => simp [InitData.listSize]
  | cons d ds ih => rw [listSize_cons]; have := initData_size_nonneg d; omega

/-! ## Inversion: a successful `initMem` passes the checks

Port of `store_init_data_aligned`, `store_init_data_list_aligned`,
`store_init_data_list_free_idents` and `init_mem_inversion` (`Globalenvs.v`). -/

/-- A successful store is aligned (`Mem.store_valid_access_3`). -/
private theorem store_aligned {chunk : MemoryChunk} {m m' : Mem} {b : Block} {p : Int}
    {v : Val} (h : Mem.store chunk m b p v = some m') : zdivides chunk.align p = true := by
  unfold Mem.store Mem.validAccess at h
  split at h
  · rename_i hv
    exact ((Bool.and_eq_true _ _).mp hv).2
  · cases h

private theorem storeInitData_ok {F V : Type} {ge : Genv F V} {m m' : Mem} {b : Block}
    {p : Int} {d : InitData} (h : Genv.storeInitData ge m b p d = some m') :
    initDataOk ge p d = true := by
  cases d with
  | Init_int8 n => exact store_aligned h
  | Init_int16 n => exact store_aligned h
  | Init_int32 n => exact store_aligned h
  | Init_int64 n => exact store_aligned h
  | Init_float32 f => exact store_aligned h
  | Init_float64 f => exact store_aligned h
  | Init_space n => exact zdivides_one p
  | Init_addrof id ofs =>
      simp only [Genv.storeInitData] at h
      cases hs : Genv.findSymbol ge id with
      | none => rw [hs] at h; cases h
      | some b' =>
          rw [hs] at h
          simp only [initDataOk, symbolBound, hs, Bool.true_and]
          exact store_aligned h

private theorem storeInitDataList_ok {F V : Type} {ge : Genv F V} {b : Block} :
    ∀ {ds : List InitData} {m m' : Mem} {p : Int},
      Genv.storeInitDataList ge m b p ds = some m' → initListOk ge p ds = true
  | [], _, _, _, _ => rfl
  | d :: ds, m, m', p, h => by
      simp only [Genv.storeInitDataList] at h
      cases hd : Genv.storeInitData ge m b p d with
      | none => rw [hd] at h; cases h
      | some m₁ =>
          rw [hd] at h
          rw [initListOk_cons, Bool.and_eq_true]
          exact ⟨storeInitData_ok hd, storeInitDataList_ok h⟩

private theorem allocGlobal_ok {F V : Type} {ge : Genv F V} {m m' : Mem} {id : Ident}
    {gv : Globvar V} (h : Genv.allocGlobal ge m (id, .Gvar gv) = some m') :
    initListOk ge 0 gv.gvarInit = true := by
  simp only [Genv.allocGlobal] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hl
      exact storeInitDataList_ok hl

private theorem allocGlobals_ok {F V : Type} {ge : Genv F V} :
    ∀ {defs : List (Ident × Globdef F V)} {m m' : Mem},
      Genv.allocGlobals ge m defs = some m' →
      ∀ id gv, (id, Globdef.Gvar gv) ∈ defs → initListOk ge 0 gv.gvarInit = true
  | [], _, _, _, _, _, hmem => by cases hmem
  | g :: defs, m, m', h, id, gv, hmem => by
      simp only [Genv.allocGlobals] at h
      cases hg : Genv.allocGlobal ge m g with
      | none => rw [hg] at h; cases h
      | some m₁ =>
          rw [hg] at h
          cases hmem with
          | head => exact allocGlobal_ok hg
          | tail _ hmem => exact allocGlobals_ok h id gv hmem

/-! ## Existence: passing the checks gives an initial memory

Port of `store_zeros_exists`, `store_init_data_exists`, `store_init_data_list_exists`,
`alloc_global_exists` and `init_mem_exists` (`Globalenvs.v`).  CompCert's `Mem.range_perm`
hypotheses are stated pointwise. -/

private theorem pmap_get_set_same {A : Type} {k : Positive} (hk : 1 ≤ k) (v : A) (pm : PMap A) :
    PMap.get k (PMap.set k v pm) = v :=
  show (PTree.get k (PTree.set k v pm.tree)).getD pm.default = v from
    (congrArg (Option.getD · pm.default) (PTree.get_set_same hk v pm.tree)).trans rfl

/-- `Mem.range_perm` from its pointwise definition. -/
private theorem rangePerm_of_forall {m : Mem} {b : Block} {k : PermKind} {q : Permission} :
    ∀ (n : Nat) (lo hi : Int), (hi - lo).toNat = n →
      (∀ ofs, lo ≤ ofs → ofs < hi → Mem.perm m b ofs k q = true) →
      Mem.rangePerm m b lo hi k q = true
  | 0, lo, hi, hn, _ => by
      rw [Mem.rangePerm]
      have : ¬ lo < hi := by omega
      simp [this]
  | n + 1, lo, hi, hn, hp => by
      rw [Mem.rangePerm]
      have hlt : lo < hi := by omega
      simp only [hlt, dite_true, Bool.and_eq_true]
      exact ⟨hp lo (Int.le_refl _) hlt,
        rangePerm_of_forall n (lo + 1) hi (by omega) (fun ofs h1 h2 => hp ofs (by omega) h2)⟩

/-- `Freeable` implies every permission (`Mem.perm_implies` with `perm_F_any`). -/
private theorem perm_of_freeable {m : Mem} {b : Block} {ofs : Int} {k : PermKind}
    (q : Permission) (h : Mem.perm m b ofs k .Freeable = true) : Mem.perm m b ofs k q = true := by
  unfold Mem.perm permOrder' at h ⊢
  cases hg : PMap.get b m.memAccess ofs k with
  | none => rw [hg] at h; cases h
  | some p' =>
      rw [hg] at h
      cases p' <;> cases q <;> simp_all [Permission.order, Permission.rank]

/-- The fresh block of `Mem.alloc` is `Freeable` on its range (`Mem.perm_alloc_2`). -/
private theorem perm_alloc_fresh {m : Mem} (hpos : 1 ≤ m.nextblock) {lo hi ofs : Int}
    {k : PermKind} (h1 : lo ≤ ofs) (h2 : ofs < hi) :
    Mem.perm (Mem.alloc m lo hi).1 (Mem.alloc m lo hi).2 ofs k .Freeable = true := by
  simp only [Mem.alloc, Mem.perm]
  rw [pmap_get_set_same hpos]
  simp [h1, h2, permOrder', Permission.order]

/-- `Mem.valid_access_store`. -/
private theorem store_exists {chunk : MemoryChunk} {m : Mem} {b : Block} {p : Int} (v : Val)
    (hperm : ∀ ofs, p ≤ ofs → ofs < p + chunk.size → Mem.perm m b ofs .Cur .Writable = true)
    (hal : zdivides chunk.align p = true) : ∃ m', Mem.store chunk m b p v = some m' := by
  have hr := rangePerm_of_forall _ p (p + chunk.size) rfl hperm
  unfold Mem.store
  rw [if_pos (by simp only [Mem.validAccess, hr, hal, Bool.and_self])]
  exact ⟨_, rfl⟩

private theorem perm_storeZeros {b' : Block} {ofs : Int} {k : PermKind} {q : Permission} :
    ∀ (n : Nat) {m m' : Mem} {b : Block} {p sz : Int}, sz.toNat = n →
      Genv.storeZeros m b p sz = some m' → Mem.perm m' b' ofs k q = Mem.perm m b' ofs k q
  | 0, m, m', b, p, sz, hn, h => by
      rw [Genv.storeZeros] at h
      have hle : sz ≤ 0 := by omega
      simp only [hle, dite_true, Option.some.injEq] at h
      rw [h]
  | n + 1, m, m', b, p, sz, hn, h => by
      rw [Genv.storeZeros] at h
      have hle : ¬ sz ≤ 0 := by omega
      simp only [hle, dite_false] at h
      cases hs : Mem.store .Mint8unsigned m b p (.Vint 0) with
      | none => rw [hs] at h; cases h
      | some m₁ =>
          rw [hs] at h
          rw [perm_storeZeros n (by omega) h, Mem.perm_store hs]

private theorem storeZeros_exists {b : Block} :
    ∀ (n : Nat) {m : Mem} {p sz : Int}, sz.toNat = n →
      (∀ ofs, p ≤ ofs → ofs < p + sz → Mem.perm m b ofs .Cur .Writable = true) →
      ∃ m', Genv.storeZeros m b p sz = some m'
  | 0, m, p, sz, hn, _ => by
      rw [Genv.storeZeros]
      have hle : sz ≤ 0 := by omega
      simp [hle]
  | n + 1, m, p, sz, hn, hperm => by
      rw [Genv.storeZeros]
      have hle : ¬ sz ≤ 0 := by omega
      simp only [hle, dite_false]
      obtain ⟨m₁, hs⟩ := store_exists (chunk := .Mint8unsigned) (m := m) (b := b) (p := p)
        (.Vint 0)
        (fun ofs h1 h2 => hperm ofs h1 (by simp [MemoryChunk.size] at h2; omega))
        (by simp [MemoryChunk.align, zdivides, zmod])
      rw [hs]
      exact storeZeros_exists n (by omega) (fun ofs h1 h2 => by
        rw [Mem.perm_store hs]; exact hperm ofs (by omega) (by omega))

private theorem perm_storeInitData {F V : Type} {ge : Genv F V} {m m' : Mem} {b b' : Block}
    {p ofs : Int} {d : InitData} {k : PermKind} {q : Permission}
    (h : Genv.storeInitData ge m b p d = some m') :
    Mem.perm m' b' ofs k q = Mem.perm m b' ofs k q := by
  cases d with
  | Init_int8 n => exact Mem.perm_store h
  | Init_int16 n => exact Mem.perm_store h
  | Init_int32 n => exact Mem.perm_store h
  | Init_int64 n => exact Mem.perm_store h
  | Init_float32 f => exact Mem.perm_store h
  | Init_float64 f => exact Mem.perm_store h
  | Init_space n =>
      simp only [Genv.storeInitData, Option.some.injEq] at h
      rw [h]
  | Init_addrof id o =>
      simp only [Genv.storeInitData] at h
      cases hs : Genv.findSymbol ge id with
      | none => rw [hs] at h; cases h
      | some b'' => rw [hs] at h; exact Mem.perm_store h

private theorem perm_storeInitDataList {F V : Type} {ge : Genv F V} {b b' : Block} {ofs : Int}
    {k : PermKind} {q : Permission} :
    ∀ {ds : List InitData} {m m' : Mem} {p : Int},
      Genv.storeInitDataList ge m b p ds = some m' →
      Mem.perm m' b' ofs k q = Mem.perm m b' ofs k q
  | [], m, m', p, h => by
      simp only [Genv.storeInitDataList, Option.some.injEq] at h
      rw [h]
  | d :: ds, m, m', p, h => by
      simp only [Genv.storeInitDataList] at h
      cases hd : Genv.storeInitData ge m b p d with
      | none => rw [hd] at h; cases h
      | some m₁ =>
          rw [hd] at h
          rw [perm_storeInitDataList h, perm_storeInitData hd]

private theorem storeInitData_exists {F V : Type} {ge : Genv F V} {m : Mem} {b : Block}
    {p : Int} {d : InitData}
    (hperm : ∀ ofs, p ≤ ofs → ofs < p + d.size → Mem.perm m b ofs .Cur .Writable = true)
    (hok : initDataOk ge p d = true) : ∃ m', Genv.storeInitData ge m b p d = some m' := by
  cases d with
  | Init_int8 n => exact store_exists _ hperm hok
  | Init_int16 n => exact store_exists _ hperm hok
  | Init_int32 n => exact store_exists _ hperm hok
  | Init_int64 n => exact store_exists _ hperm hok
  | Init_float32 f => exact store_exists _ hperm hok
  | Init_float64 f => exact store_exists _ hperm hok
  | Init_space n => exact ⟨m, rfl⟩
  | Init_addrof id o =>
      simp only [initDataOk, Bool.and_eq_true] at hok
      obtain ⟨hsym, hal⟩ := hok
      simp only [Genv.storeInitData]
      cases hs : Genv.findSymbol ge id with
      | none => simp only [symbolBound, hs] at hsym; cases hsym
      | some b' =>
          exact store_exists _ hperm hal

private theorem storeInitDataList_exists {F V : Type} {ge : Genv F V} {b : Block} :
    ∀ {ds : List InitData} {m : Mem} {p : Int},
      (∀ ofs, p ≤ ofs → ofs < p + InitData.listSize ds →
        Mem.perm m b ofs .Cur .Writable = true) →
      initListOk ge p ds = true →
      ∃ m', Genv.storeInitDataList ge m b p ds = some m'
  | [], m, _, _, _ => ⟨m, rfl⟩
  | d :: ds, m, p, hperm, hok => by
      rw [initListOk_cons, Bool.and_eq_true] at hok
      rw [listSize_cons] at hperm
      have hd0 := initData_size_nonneg d
      have hl0 := listSize_nonneg ds
      obtain ⟨m₁, hd⟩ := storeInitData_exists (ge := ge) (m := m) (b := b)
        (fun ofs h1 h2 => hperm ofs h1 (by omega)) hok.1
      simp only [Genv.storeInitDataList, hd]
      exact storeInitDataList_exists (fun ofs h1 h2 => by
        rw [perm_storeInitData hd]; exact hperm ofs (by omega) (by omega)) hok.2

/-- `Mem.range_perm_drop_2`. -/
private theorem dropPerm_exists {m : Mem} {b : Block} {lo hi : Int} (q : Permission)
    (hperm : ∀ ofs, lo ≤ ofs → ofs < hi → Mem.perm m b ofs .Cur .Freeable = true) :
    ∃ m', Mem.dropPerm m b lo hi q = some m' := by
  unfold Mem.dropPerm
  rw [if_pos (rangePerm_of_forall _ lo hi rfl hperm)]
  exact ⟨_, rfl⟩

private theorem allocGlobal_exists {F V : Type} {ge : Genv F V} {m : Mem} (hwf : Mem.Wf m)
    (idg : Ident × Globdef F V)
    (hok : ∀ gv, idg.2 = .Gvar gv → initListOk ge 0 gv.gvarInit = true) :
    ∃ m', Genv.allocGlobal ge m idg = some m' := by
  have hpos := hwf.nextblockPos
  rcases idg with ⟨id, g⟩
  cases g with
  | Gfun f =>
      exact dropPerm_exists _ (fun ofs h1 h2 => perm_alloc_fresh hpos h1 h2)
  | Gvar gv =>
      have hl := hok gv rfl
      simp only [Genv.allocGlobal]
      have hfree : ∀ ofs, 0 ≤ ofs → ofs < InitData.listSize gv.gvarInit →
          Mem.perm (Mem.alloc m 0 (InitData.listSize gv.gvarInit)).1
            (Mem.alloc m 0 (InitData.listSize gv.gvarInit)).2 ofs .Cur .Freeable = true :=
        fun ofs h1 h2 => perm_alloc_fresh hpos h1 h2
      obtain ⟨m₂, hz⟩ := storeZeros_exists (b := (Mem.alloc m 0 (InitData.listSize gv.gvarInit)).2)
        _ (m := (Mem.alloc m 0 (InitData.listSize gv.gvarInit)).1) (p := 0)
        (sz := InitData.listSize gv.gvarInit) rfl
        (fun ofs h1 h2 => perm_of_freeable _ (hfree ofs h1 (by omega)))
      have hfree₂ : ∀ ofs, 0 ≤ ofs → ofs < InitData.listSize gv.gvarInit →
          Mem.perm m₂ (Mem.alloc m 0 (InitData.listSize gv.gvarInit)).2 ofs .Cur .Freeable = true :=
        fun ofs h1 h2 => (perm_storeZeros _ rfl hz).trans (hfree ofs h1 h2)
      obtain ⟨m₃, hi⟩ := storeInitDataList_exists (ge := ge) (m := m₂) (p := 0)
        (fun ofs h1 h2 => perm_of_freeable _ (hfree₂ ofs h1 (by omega))) hl
      have hfree₃ : ∀ ofs, 0 ≤ ofs → ofs < InitData.listSize gv.gvarInit →
          Mem.perm m₃ (Mem.alloc m 0 (InitData.listSize gv.gvarInit)).2 ofs .Cur .Freeable = true :=
        fun ofs h1 h2 => (perm_storeInitDataList hi).trans (hfree₂ ofs h1 h2)
      obtain ⟨m₄, hd⟩ := dropPerm_exists (Genv.permGlobvar gv) hfree₃
      exact ⟨m₄, by simp only [hz, hi, hd]⟩

private theorem allocGlobals_exists {F V : Type} {ge : Genv F V} :
    ∀ {defs : List (Ident × Globdef F V)} {m : Mem}, Mem.Wf m →
      (∀ id gv, (id, Globdef.Gvar gv) ∈ defs → initListOk ge 0 gv.gvarInit = true) →
      ∃ m', Genv.allocGlobals ge m defs = some m'
  | [], m, _, _ => ⟨m, rfl⟩
  | g :: defs, m, hwf, hok => by
      obtain ⟨m₁, hg⟩ := allocGlobal_exists hwf g (fun gv hgv => by
        rcases g with ⟨id, g⟩
        simp only at hgv
        subst hgv
        exact hok id gv (List.mem_cons_self ..))
      simp only [Genv.allocGlobals, hg]
      exact allocGlobals_exists (Mem.wf_allocGlobal hwf hg)
        (fun id gv hmem => hok id gv (List.mem_cons_of_mem _ hmem))

/-! ## The equivalence -/

private theorem initMemOk_iff {F V : Type} (p : Program F V) :
    initMemOk p = true ↔
      ∀ id gv, (id, Globdef.Gvar gv) ∈ p.progDefs →
        initListOk (Genv.globalenv p) 0 gv.gvarInit = true := by
  simp only [initMemOk, List.all_eq_true, List.mem_filterMap]
  constructor
  · intro h id gv hmem
    exact h _ ⟨_, hmem, rfl⟩
  · rintro h ds ⟨⟨id, g⟩, hmem, hds⟩
    cases g with
    | Gfun f => cases hds
    | Gvar gv => cases hds; exact h id gv hmem

/-- Exact equivalence with the port's initial memory, for every program. -/
theorem initMem_isSome_eq {F V : Type} (p : Program F V) :
    (Genv.initMem p).isSome = initMemOk p := by
  apply Bool.eq_iff_iff.mpr
  rw [initMemOk_iff]
  constructor
  · intro h
    cases hm : Genv.initMem p with
    | none => rw [hm] at h; cases h
    | some m => exact allocGlobals_ok hm
  · intro h
    obtain ⟨m, hm⟩ := allocGlobals_exists (ge := Genv.globalenv p) (m := Mem.empty) Mem.wf_empty h
    simp only [Genv.initMem, hm, Option.isSome_some]

end SafeCompCert.InitMemFast
