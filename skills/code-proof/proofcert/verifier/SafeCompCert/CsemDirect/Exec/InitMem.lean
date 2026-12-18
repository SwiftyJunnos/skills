/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Common.Globalenvs
import CompCert.Lib.MapsProof

/-!
# Executable Cstrategy: a fast initial memory

Track `csd-exec2` (plan `docs/PLAN_CSEM_DIRECT.md`, §2.4, M6b).

The port's `Genv.initMem` zero-fills every global variable byte by byte (`Genv.storeZeros`, one
`Mem.store` per byte). In the kernel this is quadratic in the size of the variable (each store
re-reads the permissions of a memory built by all the previous stores: 16 KB took 102 s, zlib's
`crc_table` 188 s, review `csd-exec-review2`). This module gives a computation of the same
initial memory in which the zero-filling of a variable checks the permissions once, on the
memory before the stores, and updates only the contents:

* `rangePermN m b lo n k p`: `Mem.rangePerm m b lo (lo + n) k p` by structural recursion on `n`
  (`rangePerm_eq`);
* `storeZerosFast m b p n` (`storeZerosFast_eq : … = Genv.storeZeros m b p n`);
* `dropPermFast` (`dropPermFast_eq : … = Mem.dropPerm …`);
* `allocGlobalFast`, `allocGlobalsFast`, `initMemFast` (`initMemFast_eq : initMemFast p =
  Genv.initMem p`), the port's definitions with these two replacements.
-/

namespace SafeCompCert.CsemDirect.Exec

open CompCert

/-! ## Radix trees: setting a key twice -/

theorem ptree_set_set {A : Type} (v v' : A) :
    ∀ (p : Positive) (t : PTree A), PTree.set p v' (PTree.set p v t) = PTree.set p v' t := by
  intro p t
  induction p, t using PTree.set.induct with
  | case1 p m h1 h2 =>
      cases m with
      | Leaf => simp only [PTree.set.eq_1 p v, PTree.set.eq_1 p v', dif_pos h1, if_pos h2]
      | Node l o r =>
          simp only [PTree.set.eq_2 p v, PTree.set.eq_2 p v', dif_pos h1, if_pos h2]
  | case2 p h1 h2 =>
      simp only [PTree.set.eq_1 p v, PTree.set.eq_1 p v', PTree.set.eq_2 p v', dif_pos h1, if_neg h2]
  | case3 p h1 h2 l o r =>
      simp only [PTree.set.eq_2 p v, PTree.set.eq_2 p v', dif_pos h1, if_neg h2]
  | case4 p h1 h2 ih =>
      simp only [PTree.set.eq_1 p v, PTree.set.eq_1 p v', PTree.set.eq_2 p v', dif_neg h1,
        if_pos h2, ih]
  | case5 p h1 h2 ih =>
      simp only [PTree.set.eq_1 p v, PTree.set.eq_1 p v', PTree.set.eq_2 p v', dif_neg h1,
        if_neg h2, ih]
  | case6 p h1 l o r h2 ih =>
      simp only [PTree.set.eq_2 p v, PTree.set.eq_2 p v', dif_neg h1, if_pos h2, ih]
  | case7 p h1 l o r h2 ih =>
      simp only [PTree.set.eq_2 p v, PTree.set.eq_2 p v', dif_neg h1, if_neg h2, ih]

theorem pmap_set_set {A : Type} (p : Positive) (v v' : A) (m : PMap A) :
    PMap.set p v' (PMap.set p v m) = PMap.set p v' m := by
  simp only [PMap.set, ptree_set_set]

theorem pmap_set_zero {A : Type} (v : A) (m : PMap A) : PMap.set 0 v m = m := by
  cases m
  simp only [PMap.set]
  congr 1
  rename_i t
  cases t with
  | Leaf => simp [PTree.set.eq_1]
  | Node l o r => simp [PTree.set.eq_2]

theorem pmap_get_set_same {A : Type} {p : Positive} (hp : 1 ≤ p) (v : A) (m : PMap A) :
    PMap.get p (PMap.set p v m) = v := by
  simp only [PMap.get, PMap.set, PTree.get_set_same hp, Option.getD_some]

/-- Updating the contents of one entry twice. -/
theorem pmap_update_update {A : Type} (p : Positive) (X : A) (f : A → A) (c : PMap A) :
    PMap.set p (f (PMap.get p (PMap.set p X c))) (PMap.set p X c) = PMap.set p (f X) c := by
  by_cases hp : p = 0
  · subst hp
    simp only [pmap_set_zero]
  · rw [pmap_get_set_same (Nat.pos_of_ne_zero hp), pmap_set_set]

/-! ## Permission ranges -/

/-- `Mem.rangePerm m b lo (lo + n) k p`, by structural recursion on `n`. -/
def rangePermN (m : Mem) (b : Block) (lo : Int) (k : PermKind) (p : Permission) : Nat → Bool
  | 0 => true
  | n + 1 => Mem.perm m b lo k p && rangePermN m b (lo + 1) k p n

theorem rangePermN_eq (m : Mem) (b : Block) (k : PermKind) (p : Permission) :
    ∀ (n : Nat) (lo : Int), rangePermN m b lo k p n = Mem.rangePerm m b lo (lo + n) k p
  | 0, lo => by
      rw [Mem.rangePerm, dif_neg (by omega)]
      rfl
  | n + 1, lo => by
      rw [Mem.rangePerm, dif_pos (by omega), rangePermN, rangePermN_eq m b k p n (lo + 1)]
      congr 2
      omega

theorem rangePermN_congr {m₁ m₂ : Mem} (h : m₁.memAccess = m₂.memAccess) (b : Block)
    (k : PermKind) (p : Permission) :
    ∀ (n : Nat) (lo : Int), rangePermN m₁ b lo k p n = rangePermN m₂ b lo k p n
  | 0, _ => rfl
  | n + 1, lo => by
      simp only [rangePermN, Mem.perm, h, rangePermN_congr h b k p n (lo + 1)]

theorem rangePerm_eq (m : Mem) (b : Block) (lo hi : Int) (k : PermKind) (p : Permission) :
    Mem.rangePerm m b lo hi k p = rangePermN m b lo k p (hi - lo).toNat := by
  by_cases h : lo < hi
  · rw [rangePermN_eq]
    congr 1
    omega
  · rw [Mem.rangePerm, dif_neg h]
    rw [show (hi - lo).toNat = 0 by omega]
    rfl

/-! ## Zero-filling -/

/-- The contents of one block after `n` zero-byte stores from offset `p`. -/
def zeroFill : Int → Nat → ZMap Memval → ZMap Memval
  | _, 0, c => c
  | p, n + 1, c => zeroFill (p + 1) n (Mem.setN (encodeVal .Mint8unsigned (.Vint 0)) p c)

/-- `Genv.storeZeros`, with one permission check on the memory before the stores. -/
def storeZerosFast (m : Mem) (b : Block) (p n : Int) : Option Mem :=
  if n ≤ 0 then some m
  else if rangePermN m b p .Cur .Writable n.toNat then
    some { m with
      memContents := PMap.set b (zeroFill p n.toNat (PMap.get b m.memContents)) m.memContents }
  else none

theorem store_zero (m : Mem) (b : Block) (p : Int) :
    Mem.store .Mint8unsigned m b p (.Vint 0) =
      if Mem.perm m b p .Cur .Writable then
        some { m with
          memContents := PMap.set b (Mem.setN (encodeVal .Mint8unsigned (.Vint 0)) p
            (PMap.get b m.memContents)) m.memContents }
      else none := by
  have hal : zdivides (MemoryChunk.Mint8unsigned.align) p = true := by
    simp [zdivides, zmod, MemoryChunk.align]
  have hr : Mem.rangePerm m b p (p + MemoryChunk.Mint8unsigned.size) .Cur .Writable =
      Mem.perm m b p .Cur .Writable := by
    rw [rangePerm_eq, show (p + MemoryChunk.Mint8unsigned.size - p).toNat = 1 by
      simp only [MemoryChunk.size]; omega]
    simp [rangePermN]
  simp only [Mem.store, Mem.validAccess, hr, hal, Bool.and_true]

theorem storeZeros_nat (b : Block) :
    ∀ (n : Nat) (m : Mem) (p : Int),
      Genv.storeZeros m b p n = storeZerosFast m b p n
  | 0, m, p => by
      rw [Genv.storeZeros, dif_pos (show ((0 : Nat) : Int) ≤ 0 by omega), storeZerosFast,
        if_pos (show ((0 : Nat) : Int) ≤ 0 by omega)]
  | n + 1, m, p => by
      rw [Genv.storeZeros, dif_neg (show ¬ ((n + 1 : Nat) : Int) ≤ 0 by omega), store_zero]
      unfold storeZerosFast
      rw [if_neg (show ¬ ((n + 1 : Nat) : Int) ≤ 0 by omega), show ((n + 1 : Nat) : Int).toNat = n + 1 by omega, rangePermN]
      by_cases hperm : Mem.perm m b p .Cur .Writable
      · rw [if_pos hperm, hperm, Bool.true_and]
        simp only
        rw [show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega, storeZeros_nat b n]
        unfold storeZerosFast
        by_cases hn : n = 0
        · subst hn
          simp [zeroFill, rangePermN]
        · rw [if_neg (show ¬ ((n : Nat) : Int) ≤ 0 by omega), show ((n : Nat) : Int).toNat = n by omega]
          have hacc : rangePermN { m with
              memContents := PMap.set b (Mem.setN (encodeVal .Mint8unsigned (.Vint 0)) p
                (PMap.get b m.memContents)) m.memContents } b (p + 1) .Cur .Writable n =
              rangePermN m b (p + 1) .Cur .Writable n := by
            apply rangePermN_congr; rfl
          rw [hacc]
          split
          · simp only [Option.some.injEq]
            rw [pmap_update_update b _ (zeroFill (p + 1) n)]
            rfl
          · rfl
      · rw [if_neg hperm]
        simp [hperm]

theorem storeZerosFast_eq (m : Mem) (b : Block) (p n : Int) :
    storeZerosFast m b p n = Genv.storeZeros m b p n := by
  by_cases hn : n ≤ 0
  · rw [Genv.storeZeros, dif_pos hn, storeZerosFast, if_pos hn]
  · have := storeZeros_nat b n.toNat m p
    rw [show ((n.toNat : Nat) : Int) = n by omega] at this
    exact this.symm

/-! ## Dropping permissions -/

/-- `Mem.dropPerm`, with the structural permission check. -/
def dropPermFast (m : Mem) (b : Block) (lo hi : Int) (p : Permission) : Option Mem :=
  if rangePermN m b lo .Cur .Freeable (hi - lo).toNat then
    let old := PMap.get b m.memAccess
    let acc := fun ofs k => if lo ≤ ofs && ofs < hi then some p else old ofs k
    some { m with memAccess := PMap.set b acc m.memAccess }
  else none

theorem dropPermFast_eq (m : Mem) (b : Block) (lo hi : Int) (p : Permission) :
    dropPermFast m b lo hi p = Mem.dropPerm m b lo hi p := by
  simp only [dropPermFast, Mem.dropPerm, rangePerm_eq]

/-! ## Initialisation data -/

/-- `Mem.validAccess` with the structural permission check. -/
def validAccessN (m : Mem) (chunk : MemoryChunk) (b : Block) (ofs : Int) (p : Permission) :
    Bool :=
  rangePermN m b ofs .Cur p chunk.size.toNat && zdivides chunk.align ofs

theorem validAccessN_eq (m : Mem) (chunk : MemoryChunk) (b : Block) (ofs : Int)
    (p : Permission) : validAccessN m chunk b ofs p = Mem.validAccess m chunk b ofs p := by
  simp only [validAccessN, Mem.validAccess, rangePerm_eq]
  congr 3
  omega

/-- The store performed by one initialisation datum: `none` if the datum cannot be stored (an
unknown symbol), `some none` if it stores nothing (`Init_space`). -/
def initDatumStore {F V : Type} (ge : Genv F V) : InitData → Option (Option (MemoryChunk × Val))
  | .Init_int8 n => some (some (.Mint8unsigned, .Vint n))
  | .Init_int16 n => some (some (.Mint16unsigned, .Vint n))
  | .Init_int32 n => some (some (.Mint32, .Vint n))
  | .Init_int64 n => some (some (.Mint64, .Vlong n))
  | .Init_float32 n => some (some (.Mfloat32, .Vsingle n))
  | .Init_float64 n => some (some (.Mfloat64, .Vfloat n))
  | .Init_addrof symb ofs =>
      match Genv.findSymbol ge symb with
      | none => none
      | some b' => some (some (MemoryChunk.Mptr, .Vptr b' ofs))
  | .Init_space _ => some none

theorem storeInitData_eq {F V : Type} (ge : Genv F V) (m : Mem) (b : Block) (p : Int)
    (d : InitData) :
    Genv.storeInitData ge m b p d =
      match initDatumStore ge d with
      | none => none
      | some none => some m
      | some (some (chunk, v)) => Mem.store chunk m b p v := by
  cases d <;> simp only [Genv.storeInitData, initDatumStore]
  rename_i symb ofs
  cases Genv.findSymbol ge symb <;> rfl

/-- `Genv.storeInitDataList` on the contents `c` of block `b` only: the permissions are those
of `m` (stores do not change them). -/
def storeInitDataListFast {F V : Type} (ge : Genv F V) (m : Mem) (b : Block) :
    Int → ZMap Memval → List InitData → Option (ZMap Memval)
  | _, c, [] => some c
  | p, c, d :: ds =>
      match initDatumStore ge d with
      | none => none
      | some none => storeInitDataListFast ge m b (p + d.size) c ds
      | some (some (chunk, v)) =>
          if validAccessN m chunk b p .Writable then
            storeInitDataListFast ge m b (p + d.size) (Mem.setN (encodeVal chunk v) p c) ds
          else none

theorem storeInitDataListFast_eq {F V : Type} (ge : Genv F V) (m : Mem) (b : Block) :
    ∀ (ds : List InitData) (p : Int) (c : ZMap Memval),
      Genv.storeInitDataList ge { m with memContents := PMap.set b c m.memContents } b p ds =
        (storeInitDataListFast ge m b p c ds).map
          (fun c' => { m with memContents := PMap.set b c' m.memContents })
  | [], p, c => rfl
  | d :: ds, p, c => by
      simp only [Genv.storeInitDataList, storeInitDataListFast, storeInitData_eq]
      cases hd : initDatumStore ge d with
      | none => rfl
      | some o =>
          cases o with
          | none => exact storeInitDataListFast_eq ge m b ds (p + d.size) c
          | some cv =>
              obtain ⟨chunk, v⟩ := cv
              simp only [Mem.store, ← validAccessN_eq]
              have hv : validAccessN { m with memContents := PMap.set b c m.memContents } chunk b p
                  .Writable = validAccessN m chunk b p .Writable := by
                simp only [validAccessN]
                rw [rangePermN_congr (m₁ := { m with memContents := PMap.set b c m.memContents })
                  (m₂ := m) rfl]
              rw [hv]
              by_cases hva : validAccessN m chunk b p .Writable = true
              · rw [if_pos hva, if_pos hva]
                simp only
                rw [pmap_update_update b c (Mem.setN (encodeVal chunk v) p)]
                exact storeInitDataListFast_eq ge m b ds (p + d.size) _
              · rw [if_neg hva, if_neg hva]
                rfl

/-! ## Permissions of a freshly allocated block -/

theorem perm_alloc_same {m : Mem} {lo hi : Int} (hb : 1 ≤ (Mem.alloc m lo hi).2) (ofs : Int)
    (k : PermKind) (p : Permission) :
    Mem.perm (Mem.alloc m lo hi).1 (Mem.alloc m lo hi).2 ofs k p = (lo ≤ ofs && ofs < hi) := by
  simp only [Mem.alloc, Mem.perm] at hb ⊢
  rw [pmap_get_set_same hb]
  cases lo ≤ ofs && ofs < hi <;> cases p <;> rfl

/-- On a freshly allocated block `[lo, hi)`, a permission range holds iff it is inside. -/
theorem rangePermN_alloc {m : Mem} {lo hi : Int} (hb : 1 ≤ (Mem.alloc m lo hi).2)
    {m' : Mem} (hacc : m'.memAccess = (Mem.alloc m lo hi).1.memAccess) (k : PermKind)
    (p : Permission) :
    ∀ (n : Nat) (q : Int), rangePermN m' (Mem.alloc m lo hi).2 q k p n =
      (decide (n = 0) || decide (lo ≤ q ∧ q + n ≤ hi))
  | 0, q => by simp [rangePermN]
  | n + 1, q => by
      rw [rangePermN_congr hacc, rangePermN, perm_alloc_same hb,
        ← rangePermN_congr hacc, rangePermN_alloc hb hacc k p n (q + 1)]
      by_cases h1 : lo ≤ q <;> by_cases h2 : q < hi <;> by_cases h3 : n = 0 <;>
        simp [h1, h2, h3] <;>
        first | omega | (rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)

/-- The same after an update of the contents. -/
theorem rangePermN_alloc_contents {m : Mem} {lo hi : Int} (hb : 1 ≤ (Mem.alloc m lo hi).2)
    (c : PMap (ZMap Memval)) (k : PermKind) (p : Permission) (n : Nat) (q : Int) :
    rangePermN { (Mem.alloc m lo hi).1 with memContents := c } (Mem.alloc m lo hi).2 q k p n =
      (decide (n = 0) || decide (lo ≤ q ∧ q + n ≤ hi)) :=
  rangePermN_alloc (m' := { (Mem.alloc m lo hi).1 with memContents := c }) hb rfl k p n q

/-- `storeInitDataListFast` on a freshly allocated block `[0, sz)`: the permission checks are
arithmetic. -/
def storeInitDataListAlloc {F V : Type} (ge : Genv F V) (sz : Int) :
    Int → ZMap Memval → List InitData → Option (ZMap Memval)
  | _, c, [] => some c
  | p, c, d :: ds =>
      match initDatumStore ge d with
      | none => none
      | some none => storeInitDataListAlloc ge sz (p + d.size) c ds
      | some (some (chunk, v)) =>
          if (decide (chunk.size.toNat = 0) || decide (0 ≤ p ∧ p + chunk.size.toNat ≤ sz)) &&
              zdivides chunk.align p then
            storeInitDataListAlloc ge sz (p + d.size) (Mem.setN (encodeVal chunk v) p c) ds
          else none

theorem storeInitDataListAlloc_eq {F V : Type} (ge : Genv F V) {m : Mem} {sz : Int}
    (hb : 1 ≤ (Mem.alloc m 0 sz).2) :
    ∀ (ds : List InitData) (p : Int) (c : ZMap Memval),
      storeInitDataListFast ge (Mem.alloc m 0 sz).1 (Mem.alloc m 0 sz).2 p c ds =
        storeInitDataListAlloc ge sz p c ds
  | [], _, _ => rfl
  | d :: ds, p, c => by
      simp only [storeInitDataListFast, storeInitDataListAlloc]
      cases initDatumStore ge d with
      | none => rfl
      | some o =>
          cases o with
          | none => exact storeInitDataListAlloc_eq ge hb ds _ c
          | some cv =>
              obtain ⟨chunk, v⟩ := cv
              simp only [validAccessN, rangePermN_alloc hb rfl]
              split <;> simp only [storeInitDataListAlloc_eq ge hb ds]

/-! ## The initial memory -/

section
variable {F V : Type}

/-- `Genv.allocGlobal` with `storeZerosFast`, `storeInitDataListFast` and `dropPermFast`: the
contents of a variable are computed on its block alone, the permissions checked once. -/
def allocGlobalFast (ge : Genv F V) (m : Mem) (idg : Ident × Globdef F V) : Option Mem :=
  match idg.2 with
  | .Gfun _ =>
      let (m1, b) := Mem.alloc m 0 1
      dropPermFast m1 b 0 1 .Nonempty
  | .Gvar v =>
      let init := v.gvarInit
      let sz := InitData.listSize init
      let (m1, b) := Mem.alloc m 0 sz
      if sz ≤ 0 then
        match Genv.storeInitDataList ge m1 b 0 init with
        | none => none
        | some m3 => dropPermFast m3 b 0 sz (Genv.permGlobvar v)
      else if 1 ≤ b then
        match storeInitDataListAlloc ge sz 0 (zeroFill 0 sz.toNat (PMap.get b m1.memContents))
            init with
        | none => none
        | some c =>
            let m3 := { m1 with memContents := PMap.set b c m1.memContents }
            let old := PMap.get b m3.memAccess
            let acc := fun ofs k => if 0 ≤ ofs && ofs < sz then some (Genv.permGlobvar v)
              else old ofs k
            some { m3 with memAccess := PMap.set b acc m3.memAccess }
      else if rangePermN m1 b 0 .Cur .Writable sz.toNat then
        match storeInitDataListFast ge m1 b 0 (zeroFill 0 sz.toNat (PMap.get b m1.memContents))
            init with
        | none => none
        | some c =>
            dropPermFast { m1 with memContents := PMap.set b c m1.memContents } b 0 sz
              (Genv.permGlobvar v)
      else none

theorem allocGlobalFast_eq (ge : Genv F V) (m : Mem) (idg : Ident × Globdef F V) :
    allocGlobalFast ge m idg = Genv.allocGlobal ge m idg := by
  obtain ⟨id, g⟩ := idg
  cases g with
  | Gfun f => simp only [allocGlobalFast, Genv.allocGlobal, dropPermFast_eq]
  | Gvar v =>
      simp only [allocGlobalFast, Genv.allocGlobal, ← storeZerosFast_eq]
      unfold storeZerosFast
      split
      · simp only [dropPermFast_eq]; rfl
      · rename_i hsz
        split
        · rename_i hb
          rw [rangePermN_alloc hb rfl, if_pos (by simp; omega)]
          simp only [storeInitDataListFast_eq, ← storeInitDataListAlloc_eq ge hb]
          cases storeInitDataListFast ge _ _ 0 _ v.gvarInit with
          | none => rfl
          | some c =>
              simp only [Option.map_some, ← dropPermFast_eq, dropPermFast]
              rw [rangePermN_alloc_contents hb, if_pos (by simp; omega)]
        · split
          · simp only [storeInitDataListFast_eq]
            cases storeInitDataListFast ge _ _ 0 _ v.gvarInit with
            | none => rfl
            | some c => simp only [Option.map_some, dropPermFast_eq]
          · rfl

def allocGlobalsFast (ge : Genv F V) (m : Mem) : List (Ident × Globdef F V) → Option Mem
  | [] => some m
  | g :: gl =>
      match allocGlobalFast ge m g with
      | none => none
      | some m' => allocGlobalsFast ge m' gl

theorem allocGlobalsFast_eq (ge : Genv F V) :
    ∀ (m : Mem) (gl : List (Ident × Globdef F V)),
      allocGlobalsFast ge m gl = Genv.allocGlobals ge m gl
  | m, [] => rfl
  | m, g :: gl => by
      simp only [allocGlobalsFast, Genv.allocGlobals, ← allocGlobalFast_eq]
      cases allocGlobalFast ge m g with
      | none => rfl
      | some m' => exact allocGlobalsFast_eq ge m' gl

/-- **The initial memory, computed fast.** -/
def initMemFast (p : Program F V) : Option Mem :=
  allocGlobalsFast (Genv.globalenv p) Mem.empty p.progDefs

theorem initMemFast_eq (p : Program F V) : initMemFast p = Genv.initMem p :=
  allocGlobalsFast_eq _ _ _

end

end SafeCompCert.CsemDirect.Exec
