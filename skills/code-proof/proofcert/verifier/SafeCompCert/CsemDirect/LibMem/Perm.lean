/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.LibMem.Word
import CompCert.Common.MemoryAllocProof
import CompCert.Common.MemoryStoreProof
import SafeCompCert.CsemDirect.Mem.LoadBytes
import CompCert.Common.EventsBuiltinMemoryProof
import CompCert.Common.MemoryInjectProof

/-!
# `LibMem`, part 2: permissions, byte ranges, loads and stores

Facts about `Mem` alone (no semantics):

* permissions: `rangePerm_iff` (a Boolean range check as a quantifier), the order of the
  permission levels (`perm_writable_readable`, `perm_readable_nonempty`, `perm_of_freeable`, …),
  `mptr_size`, weakly valid pointers (`weakValid_of_perm`, `weakValid_of_rangePerm`,
  `weakValid_of_loadbytes`, `weakValid_of_validAccess`), `perm_of_load`, `validBlock_of_perm`;
* contents (`getN_len`, `getN_split`, `rangePerm_of_le`: `CsemDirect/Mem/LoadBytes`): `getN_getElem`, `loadbytes_concat`,
  `loadbytes_split`, `loadbytes_window`, `loadbytes_length`, `load_of_loadbytes`;
* decoding and encoding of bytes: `decodeVal_byte`, `decodeVal_u16le`, `encode_byte_nat`,
  `encode_byte_int`, `encode8`, `encode16`;
* stores: stores into block `0` change nothing (`store_zero`, `storebytes_zero`); existence in a
  writable aligned range (`store_exists_of_validAccess`), the bytes
  written (`loadbytes_store`), loads and byte reads elsewhere (`loadv_store_other`,
  `loadbytes_store_other`, `loadbytes_storebytes_other`), `loadv_repr`, the frame
  `outside b P S` of a store (`unch_store`, `unch_storebytes`, `load_outside`,
  `loadbytes_outside`);
* allocation and free: `perm_alloc_self` (the permissions of the fresh block),
  `perm_alloc_fresh`, `freeList_perm_out` (a freed range has no permission left),
  `perm_freeList_inv`, `nextblock_freeList`.

**Provenance.**  Adapted from the verifier's `Compress.MemBytes` and the memory lemmas
of `Testing.ZlibCMem` and `Testing.MinizTinflMem` (verifier text), with
some lemmas replaced by local proofs:
`rangePerm_iff` is the proof of `CsemDirect/WP/Mem.lean`; `store_exists_of_validAccess`,
`perm_of_load`, `perm_nonempty_of_readable`, `mptr_size`, `perm_alloc_self`, `freeList_perm_out`,
`perm_freeList_inv`, `nextblock_freeList` are written here from the port's `Memory`
definitions and the LGPL `Memory.v` lemmas of `MemoryStoreProof` (`perm_free_*`).  Sources reused
verbatim or nearly: `validBlock_of_perm`
(`CsemDirect/Libc/Frame.lean`), `perm_nonempty` (the former `WP/Bytes.lean` `perm_nonempty'`),
`pmap_set_zero` (`CsemDirect/LocalStore/Eval.lean`), `store_zero`/`storebytes_zero` (the private
lemmas of `CsemDirect/Libc/Frame.lean`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace LibMem

open CompCert

/-- `omega` through the `Block`/`Positive` abbreviations. -/
local macro "blkomega" : tactic =>
  `(tactic| ((try simp only [CompCert.Block, CompCert.Positive] at *) ; omega))

/-! ## Ranges of permissions -/

theorem rangePerm_iff (m : Mem) (b : Block) (k : PermKind) (p : Permission) :
    ∀ (lo hi : Int), Mem.rangePerm m b lo hi k p = true ↔
      ∀ o, lo ≤ o → o < hi → Mem.perm m b o k p = true := by
  intro lo hi
  induction h : (hi - lo).toNat generalizing lo with
  | zero =>
      rw [Mem.rangePerm]
      have : ¬ lo < hi := by omega
      simp only [this, dite_false, true_iff]
      intro o h1 h2; omega
  | succ n ih =>
      rw [Mem.rangePerm]
      have hlt : lo < hi := by omega
      simp only [hlt, dite_true, Bool.and_eq_true]
      rw [ih (lo + 1) (by omega)]
      constructor
      · rintro ⟨h0, hr⟩ o h1 h2
        by_cases ho : o = lo
        · subst ho; exact h0
        · exact hr o (by omega) h2
      · intro hr
        exact ⟨hr lo (Int.le_refl _) hlt, fun o h1 h2 => hr o (by omega) h2⟩

theorem rangePerm_concat {m : Mem} {b : Block} {lo mid hi : Int} {k : PermKind} {p : Permission}
    (h₁ : Mem.rangePerm m b lo mid k p = true) (h₂ : Mem.rangePerm m b mid hi k p = true) :
    Mem.rangePerm m b lo hi k p = true := by
  rw [rangePerm_iff] at h₁ h₂ ⊢
  intro i hl hh
  by_cases hm : i < mid
  · exact h₁ i hl hm
  · exact h₂ i (by omega) hh

/-! ## The order of permissions -/

theorem perm_writable_readable {m : Mem} {b : Block} {ofs : Int} {k : PermKind}
    (hp : Mem.perm m b ofs k .Writable = true) : Mem.perm m b ofs k .Readable = true := by
  unfold Mem.perm permOrder' Permission.order Permission.rank at hp ⊢
  cases hacc : PMap.get b m.memAccess ofs k with
  | none => simp [hacc] at hp
  | some p => cases p <;> simp [hacc] at hp ⊢

theorem perm_readable_nonempty {m : Mem} {b : Block} {ofs : Int} {k : PermKind}
    (hp : Mem.perm m b ofs k .Readable = true) : Mem.perm m b ofs k .Nonempty = true := by
  unfold Mem.perm permOrder' Permission.order Permission.rank at hp ⊢
  cases hacc : PMap.get b m.memAccess ofs k with
  | none => simp [hacc] at hp
  | some p => cases p <;> simp [hacc] at hp ⊢

/-- (Name of the old `SafeCsharpminorHeapShape` lemma; statement written here.) -/
theorem perm_nonempty_of_readable {m : Mem} {b : Block} {ofs : Int} {k : PermKind}
    (hp : Mem.perm m b ofs k .Readable = true) : Mem.perm m b ofs k .Nonempty = true :=
  perm_readable_nonempty hp

theorem perm_writable_nonempty {m : Mem} {b : Block} {ofs : Int} {k : PermKind}
    (hp : Mem.perm m b ofs k .Writable = true) : Mem.perm m b ofs k .Nonempty = true :=
  perm_readable_nonempty (perm_writable_readable hp)

/-- Any permission implies `Nonempty`. -/
theorem perm_nonempty {m : Mem} {b : Block} {o : Int} {k : PermKind} {p : Permission}
    (h : Mem.perm m b o k p = true) : Mem.perm m b o k .Nonempty = true := by
  unfold Mem.perm permOrder' Permission.order Permission.rank at h ⊢
  cases hacc : PMap.get b m.memAccess o k with
  | none => simp [hacc] at h
  | some q => simp only [hacc] at h ⊢; cases q <;> rfl

theorem perm_of_freeable {m : Mem} {b : Block} {o : Int} {k : PermKind} {p : Permission}
    (h : Mem.perm m b o k .Freeable = true) : Mem.perm m b o k p = true := by
  simp only [Mem.perm, permOrder'] at h ⊢
  split at h
  · rename_i p' _
    cases p' <;> cases p <;> simp_all [Permission.order, Permission.rank]
  · cases h

/-- `Mptr` is 8 bytes. -/
theorem mptr_size : MemoryChunk.Mptr.size = 8 := by decide

/-- A permission is held only on valid blocks of a well-formed memory. -/
theorem validBlock_of_perm {m : Mem} (hwf : Mem.Wf m) {b : Block} {o : Int} {k : PermKind}
    {p : Permission} (hp : Mem.perm m b o k p = true) : Mem.validBlock m b = true := by
  cases hv : Mem.validBlock m b
  · have := hwf.nextblockNoAccess b o k hv
    unfold Mem.perm at hp
    simp [this, permOrder'] at hp
  · rfl

theorem lt_of_perm {m : Mem} (hwf : Mem.Wf m) {b : Block} {o : Int} {k : PermKind}
    {p : Permission} (hp : Mem.perm m b o k p = true) : b < m.nextblock := by
  have := validBlock_of_perm hwf hp
  simpa [Mem.validBlock] using this

/-- No permission at or above `nextblock` in a well-formed memory. -/
theorem perm_ge_nextblock {m : Mem} (hwf : Mem.Wf m) {b : Block} (hb : m.nextblock ≤ b)
    (o : Int) (k : PermKind) (p : Permission) : Mem.perm m b o k p = false := by
  cases hp : Mem.perm m b o k p
  · rfl
  · exact absurd (lt_of_perm hwf hp) (Nat.not_lt.mpr hb)

/-! ## Weakly valid pointers -/

theorem perm_weak {m : Mem} {b : Block} {p : Int}
    (hw : Mem.perm m b p .Cur .Writable = true) : Mem.validPointer m b p = true := by
  change Mem.perm m b p .Cur .Nonempty = true
  exact perm_writable_nonempty hw

theorem weakValid_of_perm {m : Mem} {b : Block} {p : Int}
    (hw : Mem.perm m b p .Cur .Writable = true) : Mem.weakValidPointer m b p = true := by
  unfold Mem.weakValidPointer; rw [perm_weak hw]; rfl

theorem weakValid_of_nonempty {m : Mem} {b : Block} {p : Int}
    (hw : Mem.perm m b p .Cur .Nonempty = true) : Mem.weakValidPointer m b p = true := by
  unfold Mem.weakValidPointer Mem.validPointer; rw [hw]; rfl

/-- The first byte of a writable access. -/
theorem perm_of_validAccess {m : Mem} {ch : MemoryChunk} {b : Block} {o : Int} {p : Permission}
    (h : Mem.validAccess m ch b o p = true) : Mem.perm m b o .Cur p = true := by
  simp only [Mem.validAccess, Bool.and_eq_true] at h
  rw [rangePerm_iff] at h
  exact h.1 o (Int.le_refl _) (by cases ch <;> simp [MemoryChunk.size] <;> omega)

/-- The first byte of a non-empty readable range is a weakly valid pointer. -/
theorem weakValid_of_loadbytes {m : Mem} {b : Block} {o n : Int} {l : List Memval}
    (h : Mem.loadbytes m b o n = some l) (hn : 1 ≤ n) : Mem.weakValidPointer m b o = true := by
  unfold Mem.loadbytes at h
  split at h
  · rename_i hp
    rw [rangePerm_iff] at hp
    exact weakValid_of_nonempty (perm_readable_nonempty (hp o (Int.le_refl _) (by omega)))
  · cases h

/-- A pointer into, or one past the end of, a nonempty readable range is weakly valid. -/
theorem weakValid_of_rangePerm {m : Mem} {b : Block} {lo hi z : Int}
    (h : Mem.rangePerm m b lo hi .Cur .Readable = true) (hlo : lo ≤ z) (hz : z ≤ hi)
    (hne : lo < hi) : Mem.weakValidPointer m b z = true := by
  rw [rangePerm_iff] at h
  unfold Mem.weakValidPointer Mem.validPointer
  by_cases hzh : z < hi
  · rw [perm_readable_nonempty (h z hlo hzh)]; rfl
  · rw [perm_readable_nonempty (h (z - 1) (by omega) (by omega))]; simp

/-- A writable access gives a weakly valid pointer at its start. -/
theorem weakValid_of_validAccess {m : Mem} {ch : MemoryChunk} {b : Block} {o : Int}
    (h : Mem.validAccess m ch b o .Writable = true) : Mem.weakValidPointer m b o = true :=
  weakValid_of_perm (perm_of_validAccess h)

/-- The range of an access. -/
theorem rangePerm_of_validAccess {m : Mem} {ch : MemoryChunk} {b : Block} {o : Int}
    {p : Permission} (h : Mem.validAccess m ch b o p = true) :
    Mem.rangePerm m b o (o + ch.size) .Cur p = true := by
  simp only [Mem.validAccess, Bool.and_eq_true] at h
  exact h.1

/-- A successful load gives the readable permission on its bytes (the name of the old
`SafeCsharpminorHeapShape` lemma; statement and proof written here). -/
theorem perm_of_load {m : Mem} {ch : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (hl : Mem.load ch m b o = some v) {i : Int} (h1 : o ≤ i) (h2 : i < o + ch.size) :
    Mem.perm m b i .Cur .Readable = true := by
  unfold Mem.load at hl
  split at hl
  · rename_i hva
    exact (rangePerm_iff _ _ _ _ _ _).1 (rangePerm_of_validAccess hva) i h1 h2
  · cases hl

theorem validBlock_of_load {m : Mem} (hwf : Mem.Wf m) {ch : MemoryChunk} {b : Block} {o : Int}
    {v : Val} (hl : Mem.load ch m b o = some v) : Mem.validBlock m b = true :=
  validBlock_of_perm hwf (perm_of_load hl (Int.le_refl o)
    (by have : 0 < ch.size := by cases ch <;> decide
        omega))

/-! ## Contents: `getN` and `loadbytes` -/

theorem getN_getElem {p : Int} {c : ZMap Memval} {bytes : List Memval}
    (h : Mem.getN bytes.length p c = bytes) {i : Nat} (hi : i < bytes.length) :
    ZMap.get (p + i) c = bytes[i]?.getD .Undef := by
  induction bytes generalizing p i with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.length_cons, Mem.getN, List.cons.injEq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have he : p + (i + 1 : Nat) = (p + 1) + i := by omega
      rw [he]
      exact ih h.2 (by simp only [List.length_cons] at hi; omega)

theorem loadbytes_length {m : Mem} {b : Block} {o n : Int} {l : List Memval}
    (h : Mem.loadbytes m b o n = some l) : l.length = n.toNat := by
  unfold Mem.loadbytes at h
  split at h
  · cases h; exact Mem.getN_len _ _ _
  · cases h

theorem loadbytes_rangePerm {m : Mem} {b : Block} {o n : Int} {l : List Memval}
    (h : Mem.loadbytes m b o n = some l) : Mem.rangePerm m b o (o + n) .Cur .Readable = true := by
  unfold Mem.loadbytes at h
  split at h
  · assumption
  · cases h

theorem loadbytes_concat {m : Mem} {b : Block} {o : Int} {n₁ n₂ : Nat} {l₁ l₂ : List Memval}
    (h₁ : Mem.loadbytes m b o n₁ = some l₁) (h₂ : Mem.loadbytes m b (o + n₁) n₂ = some l₂) :
    Mem.loadbytes m b o ((n₁ + n₂ : Nat) : Int) = some (l₁ ++ l₂) := by
  unfold Mem.loadbytes at h₁ h₂ ⊢
  by_cases hp₁ : Mem.rangePerm m b o (o + n₁) .Cur .Readable = true
  · by_cases hp₂ : Mem.rangePerm m b (o + n₁) (o + n₁ + n₂) .Cur .Readable = true
    · rw [if_pos hp₁] at h₁
      rw [if_pos hp₂] at h₂
      cases h₁; cases h₂
      have hp : Mem.rangePerm m b o (o + ((n₁ + n₂ : Nat) : Int)) .Cur .Readable = true :=
        rangePerm_concat hp₁
          (by rw [show o + ((n₁ + n₂ : Nat) : Int) = o + n₁ + n₂ by omega]; exact hp₂)
      rw [if_pos hp]
      simp only [Int.toNat_natCast]
      rw [Mem.getN_split]
    · rw [if_neg hp₂] at h₂; cases h₂
  · rw [if_neg hp₁] at h₁; cases h₁

theorem loadbytes_split {m : Mem} {b : Block} {o : Int} {n₁ n₂ : Nat} {l : List Memval}
    (h : Mem.loadbytes m b o ((n₁ + n₂ : Nat) : Int) = some l) :
    Mem.loadbytes m b o n₁ = some (l.take n₁) ∧
      Mem.loadbytes m b (o + n₁) n₂ = some (l.drop n₁) := by
  unfold Mem.loadbytes at h ⊢
  split at h
  · rename_i hp
    cases h
    simp only [Int.toNat_natCast] at *
    rw [Mem.getN_split]
    have hl := Mem.getN_len (PMap.get b m.memContents) n₁ o
    refine ⟨?_, ?_⟩
    · rw [if_pos (Mem.rangePerm_of_le (Int.le_refl _) (by omega) hp)]
      simp [List.take_append_of_le_length (Nat.le_of_eq hl.symm), List.take_of_length_le
        (Nat.le_of_eq hl)]
    · rw [if_pos (Mem.rangePerm_of_le (by omega) (by omega) hp)]
      simp [List.drop_append_of_le_length (Nat.le_of_eq hl.symm), List.drop_of_length_le
        (Nat.le_of_eq hl)]
  · cases h

theorem loadbytes_window {m : Mem} {b : Block} {o : Int} {N k n : Nat} {l : List Memval}
    (h : Mem.loadbytes m b o N = some l) (hk : k + n ≤ N) :
    Mem.loadbytes m b (o + k) n = some ((l.drop k).take n) := by
  have e : ((N : Nat) : Int) = ((k + (N - k) : Nat) : Int) := by congr 1; omega
  rw [e] at h
  have h2 := (loadbytes_split h).2
  have e2 : ((N - k : Nat) : Int) = ((n + (N - k - n) : Nat) : Int) := by congr 1; omega
  rw [e2] at h2
  exact (loadbytes_split h2).1

theorem load_of_loadbytes {m : Mem} {ch : MemoryChunk} {b : Block} {o : Int} {bytes : List Memval}
    (h : Mem.loadbytes m b o ch.size = some bytes) (hal : zdivides ch.align o = true) :
    Mem.load ch m b o = some (decodeVal ch bytes) := by
  unfold Mem.loadbytes at h
  split at h
  · rename_i hp
    have hv : Mem.validAccess m ch b o .Readable = true := by
      simp only [Mem.validAccess, hp, hal, Bool.and_self]
    simp only [Mem.load, hv, ↓reduceIte]
    simp only [Option.some.injEq] at h
    rw [← h]; rfl
  · cases h

theorem loadv_repr {ch : MemoryChunk} {m : Mem} {b : Block} {z : Int} (h0 : 0 ≤ z)
    (h1 : z ≤ Ptrofs.maxUnsigned) :
    Mem.loadv ch m (.Vptr b (Ptrofs.repr z)) = Mem.load ch m b z := by
  simp only [Mem.loadv, unsigned_reprP h0 h1]

/-! ## Decoding and encoding bytes -/

/-- An initialized byte decoded as an unsigned 8-bit value. -/
theorem decodeVal_byte (c : UInt8) :
    decodeVal .Mint8unsigned [.Byte (Wrd.repr 8 c.toNat)] = .Vint (Wrd.repr 32 c.toNat) := by
  have hb : c.toNat < 256 := c.toNat_lt
  simp only [decodeVal, projBytes, decodeInt]
  simp only [Option.map_some, revIfBe, Archi.bigEndian, Bool.false_eq_true, ↓reduceIte,
    intOfBytes]
  rw [unsigned_repr (w := 8) (z := c.toNat) (by omega) (by omega)]
  simp only [Wrd.zeroExt, show ¬ (8 : Int) ≤ 0 from by decide, ↓reduceIte]
  simp only [Int.zero_mul, Int.add_zero]
  rw [unsigned_repr (w := 32) (z := c.toNat) (by omega) (by omega)]
  change Val.Vint (Wrd.repr 32 (zmod c.toNat 256)) = _
  simp (config := { decide := true }) [zmod, Int.fmod_eq_emod, Int.emod_eq_of_lt
    (show 0 ≤ (c.toNat : Int) by omega) (show (c.toNat : Int) < 256 by omega)]

/-- Two initialized bytes decoded as an unsigned little-endian 16-bit value. -/
theorem decodeVal_u16le (a b : UInt8) :
    decodeVal .Mint16unsigned [.Byte (Wrd.repr 8 a.toNat), .Byte (Wrd.repr 8 b.toNat)] =
      .Vint (Wrd.repr 32 (a.toNat + 256 * b.toNat)) := by
  have ha : a.toNat < 256 := a.toNat_lt
  have hb : b.toNat < 256 := b.toNat_lt
  simp only [decodeVal, projBytes, decodeInt]
  simp only [Option.map_some, revIfBe, Archi.bigEndian, Bool.false_eq_true, ↓reduceIte,
    intOfBytes]
  rw [unsigned_repr (w := 8) (z := a.toNat) (by omega) (by omega),
    unsigned_repr (w := 8) (z := b.toNat) (by omega) (by omega)]
  simp only [Int.zero_mul, Int.add_zero]
  rw [show (a.toNat : Int) + b.toNat * 256 = ((a.toNat + 256 * b.toNat : Nat) : Int) by omega]
  rw [zeroExt16_repr (by omega) (by omega)]
  congr 2

theorem decode_zero16 :
    decodeVal .Mint16signed [Memval.Byte (Wrd.repr 8 0), Memval.Byte (Wrd.repr 8 0)] =
      .Vint (Wrd.repr 32 0) := by rfl

/-- A stored `int` is truncated to its low byte. -/
theorem encode_byte_nat (n : Nat) :
    encodeVal .Mint8unsigned (.Vint (Wrd.repr 32 n)) =
      [.Byte (Wrd.repr 8 (UInt8.ofNat n).toNat)] := by
  simp only [encodeVal, injBytes, encodeInt, revIfBe, Archi.bigEndian, Bool.false_eq_true,
    ↓reduceIte]
  simp only [bytesOfInt, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have h8 : (UInt8.ofNat n).toNat = n % 256 := by simp
  simp only [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt, h8]
  omega

/-- A stored `int` is truncated to its low byte (any integer). -/
theorem encode_byte_int (z : Int) :
    encodeVal .Mint8unsigned (.Vint (Wrd.repr 32 z)) =
      [.Byte (Wrd.repr 8 (UInt8.ofNat (z % 256).toNat).toNat)] := by
  simp only [encodeVal, injBytes, encodeInt, revIfBe, Archi.bigEndian, Bool.false_eq_true,
    ↓reduceIte]
  simp only [bytesOfInt, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have h8 : (UInt8.ofNat (z % 256).toNat).toNat = (z % 256).toNat % 256 := by simp
  simp only [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt, h8]
  omega

theorem encode8 {n : Nat} (h : n < 2 ^ 32) :
    encodeVal .Mint8unsigned (.Vint (Wrd.repr 32 (n : Int))) = [.Byte (Wrd.repr 8 n)] := by
  simp only [encodeVal, injBytes, encodeInt, revIfBe, Archi.bigEndian, Bool.false_eq_true,
    ↓reduceIte, bytesOfInt, List.map, unsigned_repr (w := 32) (z := n) (by omega) (by omega)]

theorem encode16 {n : Nat} (h : n < 2 ^ 32) :
    encodeVal .Mint16unsigned (.Vint (Wrd.repr 32 (n : Int))) =
      [.Byte (Wrd.repr 8 n), .Byte (Wrd.repr 8 ((n / 256 : Nat) : Int))] := by
  simp only [encodeVal, injBytes, encodeInt, revIfBe, Archi.bigEndian, Bool.false_eq_true,
    ↓reduceIte, bytesOfInt, List.map, unsigned_repr (w := 32) (z := n) (by omega) (by omega)]
  congr 3
  simp only [zdiv, Int.fdiv_eq_ediv_of_nonneg _ (show (0:Int) ≤ 256 by decide)]
  rw [Int.natCast_ediv]; rfl

/-- **Byte `i` of a range of initialized bytes**, as an `unsigned char` load (the statement of
`BytesIn` unfolded, so that both the trusted `Compress.MemSpec.BytesIn` and its restatement
`WP.BytesIn` use it). -/
theorem load_byte_of_loadbytes {m : Mem} {b : Block} {o : Int} {bs : List UInt8}
    (h : Mem.loadbytes m b o bs.length = some (bs.map fun c => .Byte (Wrd.repr 8 c.toNat)))
    {i : Nat} (hi : i < bs.length) :
    Mem.load .Mint8unsigned m b (o + i) = some (.Vint (Wrd.repr 32 (bs[i].toNat : Int))) := by
  have e : ((bs.length : Nat) : Int) = ((i + (1 + (bs.length - i - 1)) : Nat) : Int) := by
    congr 1; omega
  rw [e] at h
  have h2 := (loadbytes_split h).2
  rw [show ((1 + (bs.length - i - 1) : Nat) : Int) = ((1 + (bs.length - i - 1) : Nat) : Int)
    from rfl] at h2
  have h3 := (loadbytes_split h2).1
  have hx : ((List.map (fun c => Memval.Byte (Wrd.repr 8 c.toNat)) bs).drop i).take 1 =
      [.Byte (Wrd.repr 8 bs[i].toNat)] := by
    rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp
  rw [hx] at h3
  have hz : zdivides (MemoryChunk.Mint8unsigned).align (o + i) = true := zdiv1 _
  rw [load_of_loadbytes (ch := .Mint8unsigned) (by exact h3) hz, decodeVal_byte]

/-- The bytes of a range read by `loadbytes` are readable. -/
theorem perm_of_loadbytes {m : Mem} {b : Block} {o n : Int} {l : List Memval}
    (h : Mem.loadbytes m b o n = some l) {x : Int} (h1 : o ≤ x) (h2 : x < o + n) :
    Mem.perm m b x .Cur .Readable = true :=
  (rangePerm_iff m b .Cur .Readable _ _).1 (loadbytes_rangePerm h) x h1 h2

/-! ## Stores -/

/-- A store in a writable aligned range succeeds. -/
theorem store_exists_of_validAccess {m : Mem} {ch : MemoryChunk} {b : Block} {o : Int}
    (h : Mem.validAccess m ch b o .Writable = true) (v : Val) :
    ∃ m', Mem.store ch m b o v = some m' := by
  unfold Mem.store
  rw [if_pos h]
  exact ⟨_, rfl⟩

theorem storebytes_exists_of_rangePerm {m : Mem} {b : Block} {o : Int} {bytes : List Memval}
    (h : Mem.rangePerm m b o (o + (bytes.length : Int)) .Cur .Writable = true) :
    ∃ m', Mem.storebytes m b o bytes = some m' := by
  unfold Mem.storebytes
  rw [if_pos h]
  exact ⟨_, rfl⟩

theorem pmap_set_zero {A : Type} (v : A) (pm : PMap A) : PMap.set 0 v pm = pm := by
  cases pm with
  | mk d t =>
      simp only [PMap.set]
      congr 1
      rw [PTree.set.eq_def]; simp

/-- A byte store into block `0` (not a block) changes nothing. -/
theorem storebytes_zero {m m' : Mem} {ofs : Int} {bytes : List Memval}
    (hs : Mem.storebytes m 0 ofs bytes = some m') : m' = m := by
  unfold Mem.storebytes at hs
  split at hs
  · cases hs
    rw [pmap_set_zero]
  · cases hs

/-- A store into block `0` (not a block) changes nothing. -/
theorem store_zero {chunk : MemoryChunk} {m m' : Mem} {ofs : Int} {v : Val}
    (hs : Mem.store chunk m 0 ofs v = some m') : m' = m := by
  unfold Mem.store at hs
  split at hs
  · cases hs
    rw [pmap_set_zero]
  · cases hs

/-- The bytes written by a store. -/
theorem loadbytes_store {m m' : Mem} {ch : MemoryChunk} {b : Block} {p : Int} {v : Val}
    (hb : 1 ≤ b) (hs : Mem.store ch m b p v = some m') :
    Mem.loadbytes m' b p (encodeVal ch v).length = some (encodeVal ch v) :=
  Mem.loadbytes_storebytes_same hb (Mem.store_to_storebytes hs)

/-- A load elsewhere is kept by a store. -/
theorem loadv_store_other {m m' : Mem} {sch lch : MemoryChunk} {b b' : Block} {p q : Int}
    {v w : Val} (hb : 1 ≤ b) (hst : Mem.store sch m b p v = some m') (h0 : 0 ≤ q)
    (h1 : q ≤ Ptrofs.maxUnsigned) (hl : Mem.loadv lch m (.Vptr b' (Ptrofs.repr q)) = some w)
    (hd : b' ≠ b ∨ q + lch.size ≤ p ∨ p + sch.size ≤ q) :
    Mem.loadv lch m' (.Vptr b' (Ptrofs.repr q)) = some w := by
  rw [loadv_repr h0 h1] at hl ⊢
  exact Mem.load_store_other hb hst hl hd

/-- Bytes elsewhere are kept by a store. -/
theorem loadbytes_store_other {m m' : Mem} {ch : MemoryChunk} {b b' : Block} {p o n : Int}
    {v : Val} {l : List Memval} (hb : 1 ≤ b) (hs : Mem.store ch m b p v = some m')
    (hv : b' < m.nextblock) (hl : Mem.loadbytes m b' o n = some l)
    (hd : b' ≠ b ∨ o + n ≤ p ∨ p + ch.size ≤ o) : Mem.loadbytes m' b' o n = some l := by
  have hu := CompCert.storeUnchangedOn (P := fun b'' i => b'' ≠ b ∨ i < p ∨ p + ch.size ≤ i)
    hb hs (fun i h1 h2 hP => by rcases hP with h | h | h <;> first | exact h rfl | omega)
  refine Mem.loadbytes_unchangedOn hu (by simpa [Mem.validBlock] using hv)
    (fun i h1 h2 => ?_) hl
  rcases hd with h | h | h
  · exact .inl h
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

/-- Bytes elsewhere are kept by a `storebytes`. -/
theorem loadbytes_storebytes_other {m m' : Mem} {b b' : Block} {p o n : Int}
    {l l' : List Memval} (hb : 1 ≤ b) (hs : Mem.storebytes m b p l' = some m')
    (hv : b' < m.nextblock) (hl : Mem.loadbytes m b' o n = some l)
    (hd : b' ≠ b ∨ o + n ≤ p ∨ p + l'.length ≤ o) : Mem.loadbytes m' b' o n = some l := by
  have hu := CompCert.storebytesUnchangedOn
    (P := fun b'' i => b'' ≠ b ∨ i < p ∨ p + l'.length ≤ i)
    hb hs (fun i h1 h2 hP => by rcases hP with h | h | h <;> first | exact h rfl | omega)
  refine Mem.loadbytes_unchangedOn hu (by simpa [Mem.validBlock] using hv)
    (fun i h1 h2 => ?_) hl
  rcases hd with h | h | h
  · exact .inl h
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

/-! ## The frame of a write: `outside b P S` -/

section frame
variable {m m' : Mem} {b : Block} {P S : Int}

/-- The locations outside `[P, P + S)` of block `b`. -/
def outside (b : Block) (P S : Int) : Mem.LocPred := fun b' o => b' ≠ b ∨ o < P ∨ P + S ≤ o

theorem load_outside (hu : Mem.UnchangedOn (outside b P S) m m') (hv : b < m.nextblock)
    {ch : MemoryChunk} {o : Int} {v : Val} (hl : Mem.load ch m b o = some v)
    (hd : o + ch.size ≤ P ∨ P + S ≤ o) : Mem.load ch m' b o = some v :=
  Mem.load_unchangedOn hu (by simpa [Mem.validBlock] using hv)
    (fun i h1 h2 => .inr (by rcases hd with h | h <;> omega)) hl

theorem loadbytes_outside (hu : Mem.UnchangedOn (outside b P S) m m') (hv : b < m.nextblock)
    {o n : Int} {l : List Memval} (hl : Mem.loadbytes m b o n = some l)
    (hd : o + n ≤ P ∨ P + S ≤ o) : Mem.loadbytes m' b o n = some l :=
  Mem.loadbytes_unchangedOn hu (by simpa [Mem.validBlock] using hv)
    (fun i h1 h2 => .inr (by rcases hd with h | h <;> omega)) hl

theorem unch_store {ch : MemoryChunk} {v : Val} (hb : 1 ≤ b)
    (hs : Mem.store ch m b P v = some m') : Mem.UnchangedOn (outside b P ch.size) m m' :=
  CompCert.storeUnchangedOn hb hs (fun i h1 h2 hP => by
    rcases hP with h | h | h
    · exact h rfl
    · omega
    · omega)

theorem unch_storebytes {l : List Memval} (hb : 1 ≤ b)
    (hs : Mem.storebytes m b P l = some m') : Mem.UnchangedOn (outside b P l.length) m m' :=
  CompCert.storebytesUnchangedOn hb hs (fun i h1 h2 hP => by
    rcases hP with h | h | h
    · exact h rfl
    · omega
    · omega)

end frame

/-! ## Allocation -/

private theorem pmap_get_set_same {A : Type} {p : Positive} (hp : 1 ≤ p)
    (v : A) (m : PMap A) : PMap.get p (PMap.set p v m) = v := by
  simp only [PMap.get, PMap.set]
  rw [PTree.get_set_same hp]
  simp

/-- **The permissions of the fresh block** (name of the old `SafeCsharpminorNoLeak` lemma;
statement and proof written here): exactly the range `[lo, hi)`, at every level. -/
theorem perm_alloc_self {m : Mem} (hnb : 1 ≤ m.nextblock) {lo hi o : Int} {k : PermKind}
    {p : Permission} :
    Mem.perm (Mem.alloc m lo hi).1 m.nextblock o k p = (decide (lo ≤ o) && decide (o < hi)) := by
  simp only [Mem.alloc, Mem.perm]
  rw [pmap_get_set_same hnb]
  by_cases h1 : lo ≤ o <;> by_cases h2 : o < hi <;>
    simp [h1, h2, permOrder', Permission.order, Permission.rank] <;> cases p <;> decide

theorem perm_alloc_fresh {m : Mem} (hnb : 1 ≤ m.nextblock) {lo hi o : Int} {k : PermKind}
    {p : Permission} (h1 : lo ≤ o) (h2 : o < hi) :
    Mem.perm (Mem.alloc m lo hi).1 m.nextblock o k p = true := by
  rw [perm_alloc_self hnb]; simp [h1, h2]

theorem rangePerm_alloc_fresh {m : Mem} (hnb : 1 ≤ m.nextblock) (lo hi : Int) (k : PermKind)
    (p : Permission) : Mem.rangePerm (Mem.alloc m lo hi).1 m.nextblock lo hi k p = true :=
  (rangePerm_iff _ _ _ _ _ _).2 fun _ h1 h2 => perm_alloc_fresh hnb h1 h2

/-! ## Free -/

/-- Freeing adds no permission. -/
theorem perm_freeList_inv {l : List (Block × Int × Int)} {m m' : Mem}
    (hpos : ∀ fb lo hi, (fb, lo, hi) ∈ l → 0 < fb) (h : Mem.freeList m l = some m')
    {b : Block} {o : Int} {k : PermKind} {p : Permission} (hp : Mem.perm m' b o k p = true) :
    Mem.perm m b o k p = true := by
  induction l generalizing m with
  | nil => simp only [Mem.freeList] at h; cases h; exact hp
  | cons x l ih =>
    obtain ⟨b₁, lo₁, hi₁⟩ := x
    simp only [Mem.freeList] at h
    cases hf : Mem.free m b₁ lo₁ hi₁ with
    | none => rw [hf] at h; cases h
    | some m₁ =>
      rw [hf] at h
      exact Mem.perm_free_inv (hpos b₁ lo₁ hi₁ (List.mem_cons_self ..)) hf
        (ih (fun fb lo hi hm => hpos fb lo hi (List.mem_cons_of_mem _ hm)) h)

theorem nextblock_freeList {l : List (Block × Int × Int)} {m m' : Mem}
    (h : Mem.freeList m l = some m') : m'.nextblock = m.nextblock := by
  induction l generalizing m with
  | nil => simp only [Mem.freeList] at h; cases h; rfl
  | cons x l ih =>
    obtain ⟨b₁, lo₁, hi₁⟩ := x
    simp only [Mem.freeList] at h
    cases hf : Mem.free m b₁ lo₁ hi₁ with
    | none => rw [hf] at h; cases h
    | some m₁ =>
      rw [hf] at h
      rw [ih h, Mem.nextblock_free hf]

/-- **A freed range has no permission left** (name of the old `SafeCsharpminorNoLeak` lemma;
statement and proof written here). -/
theorem freeList_perm_out {l : List (Block × Int × Int)} {m m' : Mem}
    (hpos : ∀ fb lo hi, (fb, lo, hi) ∈ l → 0 < fb) (h : Mem.freeList m l = some m')
    {b : Block} {lo hi : Int} (hmem : (b, lo, hi) ∈ l) {o : Int} {k : PermKind}
    {p : Permission} (hp : Mem.perm m' b o k p = true) : o < lo ∨ hi ≤ o := by
  induction l generalizing m with
  | nil => cases hmem
  | cons x l ih =>
    obtain ⟨b₁, lo₁, hi₁⟩ := x
    simp only [Mem.freeList] at h
    cases hf : Mem.free m b₁ lo₁ hi₁ with
    | none => rw [hf] at h; cases h
    | some m₁ =>
      rw [hf] at h
      have hpos' : ∀ fb lo hi, (fb, lo, hi) ∈ l → 0 < fb :=
        fun fb lo hi hm => hpos fb lo hi (List.mem_cons_of_mem _ hm)
      rcases List.mem_cons.mp hmem with he | hm
      · cases he
        have hb : 1 ≤ b := hpos b lo hi (List.mem_cons_self ..)
        by_cases h1 : lo ≤ o
        · by_cases h2 : o < hi
          · have h₁ := perm_freeList_inv hpos' h hp
            rw [Mem.perm_free_removed hb hf h1 h2] at h₁
            cases h₁
          · exact .inr (by omega)
        · exact .inl (by omega)
      · exact ih hpos' h hm

theorem freeList_perm_none {l : List (Block × Int × Int)} {m m' : Mem}
    (hpos : ∀ fb lo hi, (fb, lo, hi) ∈ l → 0 < fb) (h : Mem.freeList m l = some m')
    {b : Block} {lo hi : Int} (hmem : (b, lo, hi) ∈ l) {o : Int} (h0 : lo ≤ o) (h1 : o < hi)
    (k : PermKind) (p : Permission) : Mem.perm m' b o k p = false := by
  cases hp : Mem.perm m' b o k p with
  | false => rfl
  | true => rcases freeList_perm_out hpos h hmem hp with h2 | h2 <;> omega

end LibMem
end CsemDirect
end SafeCompCert
