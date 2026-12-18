/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Common.Values

/-!
# `LibMem`, part 1: machine words and pointer offsets

The library memory vocabulary of the Csem-direct stack (track `csd-px2`, plan M10 prerequisite
PX2, `docs/csemdirect/MIGRATION_MINIZ_CJSON.md` §2.3 and §4.7).  Generic facts about
`Wrd.repr`/`Wrd.unsigned`/`Wrd.signed`, `Ptrofs` arithmetic, unsigned and signed comparisons of
in-range values, shifts and masks by constants, byte and halfword extensions, alignment
(`zdivides`).  Nothing here mentions a semantics.

**Provenance.**  Adapted from the verifier's own shared library `Compress.MemWord`,
the pure integer lemmas of `Compress.MemEvalCore` and the arithmetic lemmas of
`Testing.ZlibCMem` (`maxU`, `unsigned_reprP`, `zdiv2/4/8`) and `Testing.MinizTinflMem`
(`unsigned_repr_emod`, `signExt16_repr`).  The lemmas copied here use only the
port's `Common` modules, and every lemma whose proof or statement went through SafeC#minor
evaluation (`evalBinopR`, `Cminor.*`) was left out (the Csem-direct WP evaluates C operators
with `csp_eval`/`csp_int`).  `signed_repr32` is new.
-/

namespace SafeCompCert
namespace CsemDirect
namespace LibMem

open CompCert

/-! ## `repr` and `unsigned` -/

theorem unsigned_repr {w : Nat} {z : Int} (h0 : 0 ≤ z) (h1 : z < 2 ^ w) :
    Wrd.unsigned (Wrd.repr w z) = z := by
  simp only [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt, Int.natCast_pow]
  change ((z % (2 : Int) ^ w).toNat : Int) = z
  rw [Int.emod_eq_of_lt h0 h1]
  omega

theorem unsigned_repr64 {a : Int} (h0 : 0 ≤ a) (h1 : a < 2 ^ 64) :
    Wrd.unsigned (Wrd.repr 64 a) = a :=
  unsigned_repr h0 h1

theorem unsigned_repr32 {a : Int} (h0 : 0 ≤ a) (h1 : a < 2 ^ 32) :
    Wrd.unsigned (Wrd.repr 32 a) = a :=
  unsigned_repr h0 h1

theorem unsigned_repr_emod (w : Nat) (z : Int) : Wrd.unsigned (Wrd.repr w z) = z % 2 ^ w := by
  unfold Wrd.unsigned Wrd.repr
  simp [BitVec.toNat_ofInt]
  have : 0 ≤ z % 2 ^ w := Int.emod_nonneg _ (Int.ne_of_gt (Int.pow_pos (by decide)))
  exact Int.max_eq_left this

theorem unsigned_nonneg {w : Nat} (x : Wrd w) : 0 ≤ Wrd.unsigned x := by
  unfold Wrd.unsigned; omega

theorem unsigned_lt {w : Nat} (x : Wrd w) : Wrd.unsigned x < 2 ^ w := by
  unfold Wrd.unsigned
  have := x.isLt
  exact_mod_cast this

theorem maxUnsigned_eq : Ptrofs.maxUnsigned = 18446744073709551615 := rfl

theorem maxU : Ptrofs.maxUnsigned = 2 ^ 64 - 1 := rfl

theorem ptrofs_unsigned_repr {x : Int} (h0 : 0 ≤ x) (h1 : x ≤ Ptrofs.maxUnsigned) :
    Ptrofs.unsigned (Ptrofs.repr x) = x :=
  unsigned_repr (w := 64) h0 (by change x ≤ 2 ^ 64 - 1 at h1; omega)

/-- (`Testing.ZlibCMem.unsigned_reprP`.)  Proved on the representation of `Ptrofs` (`BitVec 64`):
`repr` is `BitVec.ofInt 64`, whose `toNat` is the remainder modulo `2 ^ 64`, which is `z` itself on
`[0, 2 ^ 64)`. -/
theorem unsigned_reprP {z : Int} (h0 : 0 ≤ z) (h1 : z ≤ Ptrofs.maxUnsigned) :
    Ptrofs.unsigned (Ptrofs.repr z) = z := by
  have hlt : z < ((2 ^ 64 : Nat) : Int) := by
    have : Ptrofs.maxUnsigned = 2 ^ 64 - 1 := rfl
    omega
  show ((BitVec.ofInt 64 z).toNat : Int) = z
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt h0 hlt, Int.toNat_of_nonneg h0]

theorem ptrofs_unsigned_nonneg (x : Ptrofs) : 0 ≤ Ptrofs.unsigned x := unsigned_nonneg x

theorem ptrofs_unsigned_le (x : Ptrofs) : Ptrofs.unsigned x ≤ Ptrofs.maxUnsigned := by
  have := unsigned_lt (w := 64) x
  rw [maxU]; change Wrd.unsigned x ≤ 2 ^ 64 - 1; omega

theorem repr64_unsigned (x : I64) : Wrd.repr 64 (Wrd.unsigned x) = x := by
  simp [Wrd.repr, Wrd.unsigned]

theorem eq_repr_of {w : Nat} {a b : Int} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ w) (hb0 : 0 ≤ b)
    (hb1 : b < 2 ^ w) : (Wrd.repr w a = Wrd.repr w b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg Wrd.unsigned h
    rwa [unsigned_repr ha0 ha1, unsigned_repr hb0 hb1] at this
  · intro h; rw [h]

/-! ## `Ptrofs` arithmetic -/

theorem ptrofs_add_repr (a b : Int) :
    Ptrofs.add (Ptrofs.repr a) (Ptrofs.repr b) = Ptrofs.repr (a + b) :=
  (BitVec.ofInt_add a b).symm

theorem ptrofs_sub_repr (a b : Int) :
    Ptrofs.sub (Ptrofs.repr a) (Ptrofs.repr b) = Ptrofs.repr (a - b) := by
  simp only [Ptrofs.sub, Ptrofs.repr, Wrd.sub, Wrd.repr]
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_ofInt, BitVec.toInt_sub]

theorem toInt64_repr (z : Int) : Ptrofs.toInt64 (Ptrofs.repr z) = Wrd.repr 64 z := by
  simp only [Ptrofs.toInt64, Ptrofs.unsigned, Ptrofs.repr]
  exact repr64_unsigned _

theorem ofInt64_repr (z : Int) : Ptrofs.ofInt64 (Wrd.repr 64 z) = Ptrofs.repr z := by
  simp only [Ptrofs.ofInt64, Ptrofs.repr]
  exact repr64_unsigned _

theorem ptrofs_repr_unsigned (o : Ptrofs) : Ptrofs.repr (Ptrofs.unsigned o) = o := by
  simp only [Ptrofs.repr, Ptrofs.unsigned, Wrd.repr, Wrd.unsigned]
  apply BitVec.eq_of_toNat_eq
  simp

/-! ## Arithmetic on `repr` -/

theorem divs_one (x : Wrd 64) : Wrd.divs x (Wrd.repr 64 1) = x := by
  have h1 : Wrd.signed (Wrd.repr 64 1) = 1 := by decide
  rw [Wrd.divs, h1]
  simp only [zquot, Int.tdiv_one, Wrd.signed, Wrd.repr]
  apply BitVec.eq_of_toInt_eq
  simp

theorem neg_repr64 (z : Int) : Wrd.neg (Wrd.repr 64 z) = Wrd.repr 64 (-z) := by
  simp only [Wrd.neg, Wrd.repr]
  apply BitVec.eq_of_toInt_eq; simp [BitVec.toInt_ofInt, BitVec.toInt_neg]

theorem neg_repr32 (z : Int) : Wrd.neg (Wrd.repr 32 z) = Wrd.repr 32 (-z) := by
  simp only [Wrd.neg, Wrd.repr]
  apply BitVec.eq_of_toInt_eq; simp [BitVec.toInt_ofInt, BitVec.toInt_neg]

theorem loword_repr (z : Int) : Wrd.loword (Wrd.repr 64 z) = Wrd.repr 32 z := by
  simp only [Wrd.loword, Wrd.repr, Wrd.unsigned]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  have h1 : (0:Int) ≤ z % ((2^64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  rw [Int.toNat_of_nonneg h1]
  congr 1
  rw [Int.emod_emod_of_dvd _ (by decide)]

theorem add_repr32 (a b : Int) : Wrd.add (Wrd.repr 32 a) (Wrd.repr 32 b) = Wrd.repr 32 (a + b) :=
  (BitVec.ofInt_add a b).symm

theorem add_repr64 (a b : Int) : Wrd.add (Wrd.repr 64 a) (Wrd.repr 64 b) = Wrd.repr 64 (a + b) :=
  (BitVec.ofInt_add a b).symm

theorem sub_repr32 (a b : Int) : Wrd.sub (Wrd.repr 32 a) (Wrd.repr 32 b) = Wrd.repr 32 (a - b) := by
  simp only [Wrd.sub, Wrd.repr]
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_ofInt, BitVec.toInt_sub]

theorem sub_repr64 (a b : Int) : Wrd.sub (Wrd.repr 64 a) (Wrd.repr 64 b) = Wrd.repr 64 (a - b) := by
  simp only [Wrd.sub, Wrd.repr]
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_ofInt, BitVec.toInt_sub]

theorem mul_repr32 (a b : Int) : Wrd.mul (Wrd.repr 32 a) (Wrd.repr 32 b) = Wrd.repr 32 (a * b) := by
  simp only [Wrd.mul, Wrd.repr]
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_ofInt, BitVec.toInt_mul]

theorem mul_repr64 (a b : Int) : Wrd.mul (Wrd.repr 64 a) (Wrd.repr 64 b) = Wrd.repr 64 (a * b) := by
  simp only [Wrd.mul, Wrd.repr]; rw [← BitVec.ofInt_mul]

theorem sub_repr_nat {w a b : Nat} (hb : b < 2 ^ w) (hle : b ≤ a) :
    Wrd.sub (Wrd.repr w a) (Wrd.repr w b) = Wrd.repr w (a - b : Nat) := by
  simpa only [Wrd.sub,Wrd.repr,BitVec.ofInt_natCast] using BitVec.ofNat_sub_ofNat_of_le a b hb hle

/-! ## Extensions -/

theorem zeroExt16_repr {z : Int} (h0 : 0 ≤ z) (h1 : z < 65536) :
    Wrd.zeroExt 16 (Wrd.repr 32 z) = Wrd.repr 32 z := by
  simp only [Wrd.zeroExt, show ¬ (16 : Int) ≤ 0 from by decide, ↓reduceIte]
  rw [unsigned_repr (w := 32) (z := z) h0 (by omega)]
  change Wrd.repr 32 (zmod z 65536) = _
  simp (config := { decide := true }) [zmod, Int.fmod_eq_emod, Int.emod_eq_of_lt h0 h1]

/-- `(unsigned char)` of an `int`: its low byte (`Wrd` form). -/
theorem zeroExt8_repr_w (z : Int) :
    Wrd.zeroExt 8 (Wrd.repr 32 z) = Wrd.repr 32 (z % 256) := by
  simp only [Wrd.zeroExt, show ¬ (8:Int) ≤ 0 by decide, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt, zmod, twoPowerNat, Int.fmod_eq_emod]
  simp
  omega

/-- `(unsigned char)` of an `int`: its low byte (`Val` form, `Compress.MemEvalCore.zeroExt8_repr`). -/
theorem zeroExt8_repr (z : Int) :
    Val.zeroExt 8 (.Vint (Wrd.repr 32 z)) = .Vint (Wrd.repr 32 (z % 256)) := by
  simp only [Val.zeroExt]
  rw [zeroExt8_repr_w]

theorem signExt16_repr {v : Int} (h0 : -32768 ≤ v) (h1 : v < 32768) :
    Wrd.signExt 16 (Wrd.repr 32 v) = Wrd.repr 32 v := by
  simp only [Wrd.signExt, show ¬ ((16:Int) ≤ 0) from by decide, if_false, unsigned_repr_emod]
  rw [show twoPowerNat (Int.toNat 16) = 65536 from by decide]
  simp only [zmod, zdiv, Int.fmod_eq_emod_of_nonneg _ (by decide : (0:Int) ≤ 65536),
    Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0:Int) ≤ 2)]
  congr 1
  split <;> omega

/-! ## Signed values -/

theorem signed_repr32 {z : Int} (h0 : -2147483648 ≤ z) (h1 : z ≤ 2147483647) :
    Wrd.signed (Wrd.repr 32 z) = z := by
  simp only [Wrd.signed, Wrd.repr, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem signed_repr64 {z : Int} (h0 : -9223372036854775808 ≤ z) (h1 : z < 9223372036854775808) :
    Wrd.signed (Wrd.repr 64 z) = z := by
  simp only [Wrd.signed, Wrd.repr, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-! ## Comparisons of in-range values -/

/-- Unsigned comparison of in-range integers (any width). -/
theorem cmpu_repr (w : Nat) (c : Comparison) {a b : Int} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ w)
    (hb0 : 0 ≤ b) (hb1 : b < 2 ^ w) :
    Wrd.cmpu c (Wrd.repr w a) (Wrd.repr w b) =
      match c with
      | .Ceq => decide (a = b) | .Cne => !decide (a = b) | .Clt => decide (a < b)
      | .Cle => decide (a ≤ b) | .Cgt => decide (b < a) | .Cge => decide (b ≤ a) := by
  have hu := unsigned_repr ha0 ha1
  have hv := unsigned_repr hb0 hb1
  have he : (Wrd.repr w a == Wrd.repr w b) = decide (a = b) := by
    by_cases h : a = b
    · subst h; simp
    · simp only [h, decide_false]
      apply beq_false_of_ne
      intro h'; exact h ((eq_repr_of ha0 ha1 hb0 hb1).mp h')
  cases c <;> simp only [Wrd.cmpu, Wrd.eq, Wrd.ltu, hu, hv, he]
  · by_cases h : b < a <;> simp [h] <;> omega
  · by_cases h : a < b <;> simp [h] <;> omega

theorem cmpu64_le {a b : Int} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 64) (hb0 : 0 ≤ b)
    (hb1 : b < 2 ^ 64) : Wrd.cmpu .Cle (Wrd.repr 64 a) (Wrd.repr 64 b) = decide (a ≤ b) :=
  cmpu_repr 64 .Cle ha0 ha1 hb0 hb1
theorem cmpu64_lt {a b : Int} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 64) (hb0 : 0 ≤ b)
    (hb1 : b < 2 ^ 64) : Wrd.cmpu .Clt (Wrd.repr 64 a) (Wrd.repr 64 b) = decide (a < b) :=
  cmpu_repr 64 .Clt ha0 ha1 hb0 hb1
theorem cmpu64_ge {a b : Int} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 64) (hb0 : 0 ≤ b)
    (hb1 : b < 2 ^ 64) : Wrd.cmpu .Cge (Wrd.repr 64 a) (Wrd.repr 64 b) = decide (b ≤ a) :=
  cmpu_repr 64 .Cge ha0 ha1 hb0 hb1
theorem cmpu64_gt {a b : Int} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 64) (hb0 : 0 ≤ b)
    (hb1 : b < 2 ^ 64) : Wrd.cmpu .Cgt (Wrd.repr 64 a) (Wrd.repr 64 b) = decide (b < a) :=
  cmpu_repr 64 .Cgt ha0 ha1 hb0 hb1
theorem cmpu64_eq {a b : Int} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 64) (hb0 : 0 ≤ b)
    (hb1 : b < 2 ^ 64) : Wrd.cmpu .Ceq (Wrd.repr 64 a) (Wrd.repr 64 b) = decide (a = b) :=
  cmpu_repr 64 .Ceq ha0 ha1 hb0 hb1
theorem cmpu32_le {a b : Int} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 32) (hb0 : 0 ≤ b)
    (hb1 : b < 2 ^ 32) : Wrd.cmpu .Cle (Wrd.repr 32 a) (Wrd.repr 32 b) = decide (a ≤ b) :=
  cmpu_repr 32 .Cle ha0 ha1 hb0 hb1
theorem cmpu32_lt {a b : Int} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 32) (hb0 : 0 ≤ b)
    (hb1 : b < 2 ^ 32) : Wrd.cmpu .Clt (Wrd.repr 32 a) (Wrd.repr 32 b) = decide (a < b) :=
  cmpu_repr 32 .Clt ha0 ha1 hb0 hb1
theorem cmpu32_ge {a b : Int} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 32) (hb0 : 0 ≤ b)
    (hb1 : b < 2 ^ 32) : Wrd.cmpu .Cge (Wrd.repr 32 a) (Wrd.repr 32 b) = decide (b ≤ a) :=
  cmpu_repr 32 .Cge ha0 ha1 hb0 hb1
theorem cmpu32_gt {a b : Int} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 32) (hb0 : 0 ≤ b)
    (hb1 : b < 2 ^ 32) : Wrd.cmpu .Cgt (Wrd.repr 32 a) (Wrd.repr 32 b) = decide (b < a) :=
  cmpu_repr 32 .Cgt ha0 ha1 hb0 hb1
theorem cmpu32_eq {a b : Int} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 32) (hb0 : 0 ≤ b)
    (hb1 : b < 2 ^ 32) : Wrd.cmpu .Ceq (Wrd.repr 32 a) (Wrd.repr 32 b) = decide (a = b) :=
  cmpu_repr 32 .Ceq ha0 ha1 hb0 hb1
theorem cmpu32_ne {a b : Int} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 32) (hb0 : 0 ≤ b)
    (hb1 : b < 2 ^ 32) : Wrd.cmpu .Cne (Wrd.repr 32 a) (Wrd.repr 32 b) = !decide (a = b) :=
  cmpu_repr 32 .Cne ha0 ha1 hb0 hb1

/-- Signed `int` comparisons of `int`-range values. -/
theorem cmp_lt_repr32 {a b : Int} (ha0 : -2147483648 ≤ a) (ha1 : a ≤ 2147483647)
    (hb0 : -2147483648 ≤ b) (hb1 : b ≤ 2147483647) :
    Wrd.cmp .Clt (Wrd.repr 32 a) (Wrd.repr 32 b) = decide (a < b) := by
  simp only [Wrd.cmp, Wrd.lt, signed_repr32 ha0 ha1, signed_repr32 hb0 hb1]

theorem cmp_ge_repr32 {a b : Int} (ha0 : -2147483648 ≤ a) (ha1 : a ≤ 2147483647)
    (hb0 : -2147483648 ≤ b) (hb1 : b ≤ 2147483647) :
    Wrd.cmp .Cge (Wrd.repr 32 a) (Wrd.repr 32 b) = decide (b ≤ a) := by
  simp only [Wrd.cmp, Wrd.lt, signed_repr32 ha0 ha1, signed_repr32 hb0 hb1]
  by_cases h : a < b <;> simp [h] <;> omega

theorem cmp_eq_repr32 {a b : Int} (ha0 : -2147483648 ≤ a) (ha1 : a ≤ 2147483647)
    (hb0 : -2147483648 ≤ b) (hb1 : b ≤ 2147483647) :
    Wrd.cmp .Ceq (Wrd.repr 32 a) (Wrd.repr 32 b) = decide (a = b) := by
  simp only [Wrd.cmp, Wrd.eq]
  by_cases h : a = b
  · subst h; simp
  · have hne : Wrd.repr 32 a ≠ Wrd.repr 32 b := fun e => h (by
      have := congrArg Wrd.signed e
      rwa [signed_repr32 ha0 ha1, signed_repr32 hb0 hb1] at this)
    simp [h, hne]

theorem cmp_ne_repr32 {a b : Int} (ha0 : -2147483648 ≤ a) (ha1 : a ≤ 2147483647)
    (hb0 : -2147483648 ≤ b) (hb1 : b ≤ 2147483647) :
    Wrd.cmp .Cne (Wrd.repr 32 a) (Wrd.repr 32 b) = !decide (a = b) := by
  have := cmp_eq_repr32 ha0 ha1 hb0 hb1
  simp only [Wrd.cmp] at this ⊢
  rw [this]

theorem ptrofs_ltu_ptrAt {base : Int} {k₁ k₂ : Nat}
    (h0 : 0 ≤ base) (hb₁ : base + k₁ ≤ Ptrofs.maxUnsigned) (hb₂ : base + k₂ ≤ Ptrofs.maxUnsigned) :
    Wrd.ltu (Ptrofs.repr (base + k₁)) (Ptrofs.repr (base + k₂)) = decide (k₁ < k₂) := by
  have hu₁ : Wrd.unsigned (Ptrofs.repr (base + k₁)) = base + k₁ :=
    ptrofs_unsigned_repr (by omega) hb₁
  have hu₂ : Wrd.unsigned (Ptrofs.repr (base + k₂)) = base + k₂ :=
    ptrofs_unsigned_repr (by omega) hb₂
  unfold Wrd.ltu
  rw [hu₁, hu₂]
  by_cases h : k₁ < k₂
  · simp only [h, decide_true]; exact decide_eq_true (by omega)
  · simp only [h, decide_false]; exact decide_eq_false (by omega)

/-! ## Shifts and masks of `unsigned` values -/

theorem toNat_ofInt32 {z : Int} (h0 : 0 ≤ z) (h1 : z < 4294967296) :
    (BitVec.ofInt 32 z).toNat = z.toNat := by
  rw [BitVec.toNat_ofInt]
  congr 1
  exact Int.emod_eq_of_lt h0 (by simpa using h1)

theorem ofInt32_eq_ofNat {z : Int} (h0 : 0 ≤ z) (h1 : z < 4294967296) :
    BitVec.ofInt 32 z = BitVec.ofNat 32 z.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ofInt32 h0 h1, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- `a << 5` (no overflow). -/
theorem shl5_repr {a : Int} (h0 : 0 ≤ a) (h1 : a < 134217728) :
    Wrd.shl (Wrd.repr 32 a) (Wrd.repr 32 5) = Wrd.repr 32 (a * 32) := by
  simp only [Wrd.shl, Wrd.repr]
  have : (BitVec.ofInt 32 5).toNat = 5 := by decide
  simp only [this, ge_iff_le, Nat.reduceLeDiff, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft]
  simp only [BitVec.toNat_ofInt, Nat.reducePow]
  obtain ⟨k, rfl⟩ : ∃ k : Nat, a = k := ⟨a.toNat, by omega⟩
  have e1 : ((k : Int) % ((4294967296 : Nat) : Int)) = (k : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have e2 : ((k : Int) * 32 % ((4294967296 : Nat) : Int)) = ((k * 32 : Nat) : Int) := by omega
  rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast, Nat.shiftLeft_eq]
  omega

/-- `a >> 8` (unsigned). -/
theorem shru8_repr {a : Int} (h0 : 0 ≤ a) (h1 : a < 4294967296) :
    Wrd.shru (Wrd.repr 32 a) (Wrd.repr 32 8) = Wrd.repr 32 (a / 256) := by
  simp only [Wrd.shru, Wrd.repr]
  have : (BitVec.ofInt 32 8).toNat = 8 := by decide
  simp only [this, ge_iff_le, Nat.reduceLeDiff, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight]
  simp only [BitVec.toNat_ofInt, Nat.reducePow]
  obtain ⟨k, rfl⟩ : ∃ k : Nat, a = k := ⟨a.toNat, by omega⟩
  have e1 : ((k : Int) % ((4294967296 : Nat) : Int)) = (k : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have e2 : ((k : Int) / 256 % ((4294967296 : Nat) : Int)) = ((k / 256 : Nat) : Int) := by omega
  rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast, Nat.shiftRight_eq_div_pow]

/-- `a & 255`. -/
theorem and255_repr {a : Int} (h0 : 0 ≤ a) (h1 : a < 4294967296) :
    Wrd.and (Wrd.repr 32 a) (Wrd.repr 32 255) = Wrd.repr 32 (a % 256) := by
  simp only [Wrd.and, Wrd.repr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  simp only [BitVec.toNat_ofInt, Nat.reducePow]
  obtain ⟨k, rfl⟩ : ∃ k : Nat, a = k := ⟨a.toNat, by omega⟩
  have e1 : ((k : Int) % ((4294967296 : Nat) : Int)) = (k : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have e2 : ((k : Int) % 256 % ((4294967296 : Nat) : Int)) = ((k % 256 : Nat) : Int) := by omega
  have e3 : ((255 : Int) % ((4294967296 : Nat) : Int)) = ((2 ^ 8 - 1 : Nat) : Int) := by decide
  rw [e1, e2, e3, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast,
    Nat.and_two_pow_sub_one_eq_mod]

/-! ## Alignment -/

theorem zdiv1 (p : Int) : zdivides 1 p = true := by
  simp [zdivides, zmod]

theorem zdiv2 {p : Int} (h : p % 2 = 0) : zdivides 2 p = true := by
  simp [zdivides, zmod, Int.fmod_eq_emod_of_nonneg _ (by decide : (0:Int) ≤ 2), h]

theorem zdiv4 {p : Int} (h : p % 4 = 0) : zdivides 4 p = true := by
  simp [zdivides, zmod, Int.fmod_eq_emod_of_nonneg _ (by decide : (0:Int) ≤ 4), h]

theorem zdiv8 {p : Int} (h : p % 8 = 0) : zdivides 8 p = true := by
  simp [zdivides, zmod, Int.fmod_eq_emod_of_nonneg _ (by decide : (0:Int) ≤ 8), h]

end LibMem
end CsemDirect
end SafeCompCert
