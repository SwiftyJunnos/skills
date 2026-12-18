/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.WP.Int
import SafeCompCert.CsemDirect.WP.IntsAttr

/-!
# `CsemWP`: machine integers of every width (item 2 of M4b)

Values of C integer types are `Wrd.repr w x` with `x : Int` in range: `UR w x` (unsigned,
`0 ≤ x < 2 ^ w`) or `SR w x` (signed, `-2 ^ (w - 1) ≤ x < 2 ^ (w - 1)`), for `w` = 8, 16, 32, 64.
The lemmas below turn the operations of `Cop` (on `Wrd w = BitVec w`) into operations on `Int`
under range hypotheses, generically in `w`:

* representation: `unsigned_repr`, `signed_repr`, `toNat_repr`, `repr_inj_u`, `repr_inj_s`;
* comparisons to `decide` on `Int`: `eq_repr_u`, `eq_repr_s`, `ltu_repr`, `lt_repr`, with
  `not_decide_lt`, `not_decide_eq` for the negated forms (`Wrd.cmp`/`Wrd.cmpu` unfold to `eq`,
  `lt`, `ltu` and `!`);
* arithmetic: `add_repr`, `sub_repr`, `mul_repr`, `neg_repr` (in `WP/Int.lean`, no range
  needed), `divu_repr`, `modu_repr`, `divs_repr`, `mods_repr`;
* bits: `shru_repr`, `shl_repr`, `shr_repr`, `and_repr_mask(')` (a mask `M` with `M + 1` a power
  of two, checked by `decide` on `pow2`), `or_repr_mul(')` (disjoint halves);
* conversions: `castIntLong_u`, `castIntLong_s`, `repr_unsigned_repr` (narrowing), `zeroExt_repr`,
  `signExt_repr` (`char`/`short` casts), `ofInts_repr`, `ofInt_repr`, `ofIntu_repr`,
  `ofInt64_repr`, `ptrofs_unsigned_repr`.

The rewriting lemmas carry the attribute `csp_int_simp`; the tactic `csp_int` (`WP/Tactics.lean`)
rewrites with them, the literal simprocs, and discharges the range conditions by `decide` or
`omega` (so the bounds of the atoms must be in the context).
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert

abbrev UR (w : Nat) (x : Int) : Prop := 0 ≤ x ∧ x < 2 ^ w
abbrev SR (w : Nat) (x : Int) : Prop := -2 ^ (w - 1) ≤ x ∧ x < 2 ^ (w - 1)

theorem toNat_repr {w : Nat} {x : Int} (h : UR w x) : ((Wrd.repr w x).toNat : Int) = x := by
  simp only [Wrd.repr, BitVec.toNat_ofInt]
  have h2 : (0 : Int) < 2 ^ w := by have := Nat.two_pow_pos w; exact_mod_cast this
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by push_cast; omega))]
  push_cast
  exact Int.emod_eq_of_lt h.1 h.2

theorem unsigned_repr {w : Nat} {x : Int} (h : UR w x) : Wrd.unsigned (Wrd.repr w x) = x :=
  toNat_repr h

theorem two_pow_pred {w : Nat} (hw : 0 < w) : ((2 ^ w : Nat) : Int) = 2 * 2 ^ (w - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  simp [Nat.pow_succ]; omega

theorem signed_repr {w : Nat} {x : Int} (hw : 0 < w) (h : SR w x) : Wrd.signed (Wrd.repr w x) = x := by
  simp only [Wrd.signed, Wrd.repr, BitVec.toInt_ofInt]
  have e := two_pow_pred hw
  exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)


theorem repr_inj_u {w : Nat} {x y : Int} (hx : UR w x) (hy : UR w y)
    (h : Wrd.repr w x = Wrd.repr w y) : x = y := by
  have := congrArg Wrd.unsigned h
  rwa [unsigned_repr hx, unsigned_repr hy] at this

theorem repr_inj_s {w : Nat} {x y : Int} (hw : 0 < w) (hx : SR w x) (hy : SR w y)
    (h : Wrd.repr w x = Wrd.repr w y) : x = y := by
  have := congrArg Wrd.signed h
  rwa [signed_repr hw hx, signed_repr hw hy] at this

theorem eq_repr_u {w : Nat} {x y : Int} (hx : UR w x) (hy : UR w y) :
    Wrd.eq (Wrd.repr w x) (Wrd.repr w y) = decide (x = y) := by
  simp only [Wrd.eq]
  by_cases h : x = y
  · subst h; simp
  · have : Wrd.repr w x ≠ Wrd.repr w y := fun h' => h (repr_inj_u hx hy h')
    simp [this, h]

theorem eq_repr_s {w : Nat} {x y : Int} (hw : 0 < w) (hx : SR w x) (hy : SR w y) :
    Wrd.eq (Wrd.repr w x) (Wrd.repr w y) = decide (x = y) := by
  simp only [Wrd.eq]
  by_cases h : x = y
  · subst h; simp
  · have : Wrd.repr w x ≠ Wrd.repr w y := fun h' => h (repr_inj_s hw hx hy h')
    simp [this, h]

theorem ltu_repr {w : Nat} {x y : Int} (hx : UR w x) (hy : UR w y) :
    Wrd.ltu (Wrd.repr w x) (Wrd.repr w y) = decide (x < y) := by
  simp only [Wrd.ltu, unsigned_repr hx, unsigned_repr hy]

theorem lt_repr {w : Nat} {x y : Int} (hw : 0 < w) (hx : SR w x) (hy : SR w y) :
    Wrd.lt (Wrd.repr w x) (Wrd.repr w y) = decide (x < y) := by
  simp only [Wrd.lt, signed_repr hw hx, signed_repr hw hy]

theorem not_decide_lt (x y : Int) : (!decide (x < y)) = decide (y ≤ x) := by
  by_cases h : x < y <;> simp [h] <;> omega

theorem not_decide_eq (x y : Int) : (!decide (x = y)) = decide (x ≠ y) := by
  by_cases h : x = y <;> simp [h]

theorem divu_repr {w : Nat} {x y : Int} (hx : UR w x) (hy : UR w y) :
    Wrd.divu (Wrd.repr w x) (Wrd.repr w y) = Wrd.repr w (x / y) := by
  simp only [Wrd.divu, unsigned_repr hx, unsigned_repr hy, zdiv]
  rw [Int.fdiv_eq_ediv_of_nonneg _ hy.1]

theorem modu_repr {w : Nat} {x y : Int} (hx : UR w x) (hy : UR w y) (h0 : 0 < y) :
    Wrd.modu (Wrd.repr w x) (Wrd.repr w y) = Wrd.repr w (x % y) := by
  simp only [Wrd.modu, unsigned_repr hx, unsigned_repr hy]
  have : (y == 0) = false := by simp; omega
  rw [this]
  simp only [Bool.false_eq_true, if_false, zmod]
  rw [Int.fmod_eq_emod_of_nonneg _ (by omega)]

theorem divs_repr {w : Nat} {x y : Int} (hw : 0 < w) (hx : SR w x) (hy : SR w y) :
    Wrd.divs (Wrd.repr w x) (Wrd.repr w y) = Wrd.repr w (x.tdiv y) := by
  simp only [Wrd.divs, signed_repr hw hx, signed_repr hw hy, zquot]

theorem mods_repr {w : Nat} {x y : Int} (hw : 0 < w) (hx : SR w x) (hy : SR w y) :
    Wrd.mods (Wrd.repr w x) (Wrd.repr w y) = Wrd.repr w (x.tmod y) := by
  simp only [Wrd.mods, signed_repr hw hx, signed_repr hw hy, zrem]

theorem bv_ext {w : Nat} {a b : Wrd w} (h : (a.toNat : Int) = b.toNat) : a = b :=
  BitVec.eq_of_toNat_eq (by exact_mod_cast h)

theorem shru_repr {w : Nat} {x s : Int} (hx : UR w x) (hs : 0 ≤ s ∧ s < w) :
    Wrd.shru (Wrd.repr w x) (Wrd.repr w s) = Wrd.repr w (x / 2 ^ s.toNat) := by
  have hs' : (Wrd.repr w s).toNat = s.toNat := by
    have := toNat_repr (w := w) (x := s) ⟨hs.1, by
      have : (w : Int) < 2 ^ w := by exact_mod_cast Nat.lt_two_pow_self
      omega⟩
    omega
  simp only [Wrd.shru, hs', show ¬ s.toNat ≥ w by omega, if_false]
  have h2 : (0 : Int) < 2 ^ s.toNat := by have := Nat.two_pow_pos s.toNat; exact_mod_cast this
  have hq : UR w (x / 2 ^ s.toNat) := ⟨Int.ediv_nonneg hx.1 (Int.le_of_lt h2), by
    have := Int.ediv_le_self (2 ^ s.toNat) hx.1; omega⟩
  apply bv_ext
  rw [toNat_repr hq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := toNat_repr hx
  push_cast
  rw [this]

theorem shl_repr {w : Nat} {x s : Int} (hs : 0 ≤ s ∧ s < w) :
    Wrd.shl (Wrd.repr w x) (Wrd.repr w s) = Wrd.repr w (x * 2 ^ s.toNat) := by
  have hs' : (Wrd.repr w s).toNat = s.toNat := by
    have := toNat_repr (w := w) (x := s) ⟨hs.1, by
      have : (w : Int) < 2 ^ w := by exact_mod_cast Nat.lt_two_pow_self
      omega⟩
    omega
  simp only [Wrd.shl, hs', show ¬ s.toNat ≥ w by omega, if_false]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [Wrd.repr, BitVec.toNat_ofInt]
  have h2 : (0 : Int) < 2 ^ w := by have := Nat.two_pow_pos w; exact_mod_cast this
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast]
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  rw [Int.mul_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.mul_emod]

theorem castIntLong_u {z : Int} (h : UR 32 z) :
    castIntLong .Unsigned (Wrd.repr 32 z) = Wrd.repr 64 z := by
  simp only [castIntLong, unsigned_repr h]

theorem castIntLong_s {z : Int} (h : SR 32 z) :
    castIntLong .Signed (Wrd.repr 32 z) = Wrd.repr 64 z := by
  simp only [castIntLong, signed_repr (by decide) h]

theorem repr_unsigned_repr {w w' : Nat} (h : w' ≤ w) (x : Int) :
    Wrd.repr w' (Wrd.unsigned (Wrd.repr w x)) = Wrd.repr w' x := by
  simp only [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  have h2 : (0 : Int) < 2 ^ w := by have := Nat.two_pow_pos w; exact_mod_cast this
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by push_cast; omega))]
  congr 1
  push_cast
  obtain ⟨d, rfl⟩ : ∃ d, w = w' + d := ⟨w - w', by omega⟩
  rw [Int.pow_add, Int.emod_emod_of_dvd _ (Int.dvd_mul_right _ _)]

/-- `n` is a power of two below `2 ^ f` (structural, so `decide` evaluates it). -/
def pow2Aux : Nat → Nat → Bool
  | 0, n => n == 1
  | f + 1, n => n == 1 || (n % 2 == 0 && pow2Aux f (n / 2))

theorem pow2Aux_spec : ∀ {f n : Nat}, pow2Aux f n = true → ∃ k : Nat, n = 2 ^ k
  | 0, n, h => ⟨0, by simpa [pow2Aux] using h⟩
  | f + 1, n, h => by
    simp only [pow2Aux, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := pow2Aux_spec h2
      exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩

/-- `M` is a power of two (decidable by `decide`). -/
def pow2 (M : Int) : Bool := decide (0 ≤ M) && pow2Aux 64 M.toNat

theorem pow2_spec {M : Int} (h : pow2 M = true) : ∃ k : Nat, M = 2 ^ k := by
  simp only [pow2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, hk⟩ := pow2Aux_spec h.2
  refine ⟨k, ?_⟩
  have : (M.toNat : Int) = M := Int.toNat_of_nonneg h.1
  rw [← this, hk]; push_cast; rfl

theorem and_repr_pow {w k : Nat} (hk : k ≤ w) (x : Int) :
    Wrd.and (Wrd.repr w x) (Wrd.repr w (2 ^ k - 1)) = Wrd.repr w (x % 2 ^ k) := by
  have h2 : (0 : Int) < 2 ^ k := by have := Nat.two_pow_pos k; exact_mod_cast this
  have hkw : (2 : Int) ^ k ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hk; exact_mod_cast this
  apply bv_ext
  rw [toNat_repr ⟨Int.emod_nonneg _ (by omega), by have := Int.emod_lt_of_pos x h2; omega⟩]
  have hm : (Wrd.repr w (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
    have := toNat_repr (w := w) (x := 2 ^ k - 1) ⟨by omega, by omega⟩
    have e : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
    omega
  rw [Wrd.and, BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Wrd.repr, BitVec.toNat_ofInt]
  have h2w : (0 : Int) < 2 ^ w := by omega
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  obtain ⟨d, rfl⟩ : ∃ d, w = k + d := ⟨w - k, by omega⟩
  rw [Int.pow_add, Int.emod_emod_of_dvd _ (Int.dvd_mul_right _ _)]

theorem pow_le_of_le {k w : Nat} (h : (2 : Int) ^ k ≤ 2 ^ w) : k ≤ w := by
  have : 2 ^ k ≤ 2 ^ w := by exact_mod_cast h
  exact (Nat.pow_le_pow_iff_right (by decide)).1 this

theorem and_repr_mask {w : Nat} {M : Int} (hM : pow2 (M + 1) = true) (hle : M + 1 ≤ 2 ^ w)
    (x : Int) : Wrd.and (Wrd.repr w x) (Wrd.repr w M) = Wrd.repr w (x % (M + 1)) := by
  obtain ⟨k, hk⟩ := pow2_spec hM
  have hkw := pow_le_of_le (k := k) (w := w) (by omega)
  have e : M = 2 ^ k - 1 := by omega
  subst e
  rw [and_repr_pow hkw, Int.sub_add_cancel]

theorem and_repr_mask' {w : Nat} {M : Int} (hM : pow2 (M + 1) = true) (hle : M + 1 ≤ 2 ^ w)
    (x : Int) : Wrd.and (Wrd.repr w M) (Wrd.repr w x) = Wrd.repr w (x % (M + 1)) := by
  rw [Wrd.and, BitVec.and_comm]; exact and_repr_mask hM hle x

theorem or_repr_mul {w : Nat} {a c M : Int} (hM : pow2 M = true) (ha : 0 ≤ a ∧ a < M)
    (hc : 0 ≤ c) (hlt : c * M + a < 2 ^ w) :
    Wrd.or (Wrd.repr w a) (Wrd.repr w (c * M)) = Wrd.repr w (c * M + a) := by
  obtain ⟨k, rfl⟩ := pow2_spec hM
  have h2 : (0 : Int) < 2 ^ k := by have := Nat.two_pow_pos k; exact_mod_cast this
  have hcm : 0 ≤ c * 2 ^ k := Int.mul_nonneg hc (by omega)
  apply bv_ext
  rw [toNat_repr ⟨by omega, hlt⟩, Wrd.or, BitVec.toNat_or]
  have hA := toNat_repr (w := w) (x := a) ⟨ha.1, by omega⟩
  have hC := toNat_repr (w := w) (x := c * 2 ^ k) ⟨hcm, by omega⟩
  generalize (Wrd.repr w a).toNat = A at hA
  generalize (Wrd.repr w (c * 2 ^ k)).toNat = C at hC
  obtain ⟨c', rfl⟩ : ∃ c' : Nat, c = c' := ⟨c.toNat, by omega⟩
  have hC' : C = c' * 2 ^ k := by
    have : ((c' * 2 ^ k : Nat) : Int) = (c' : Int) * 2 ^ k := by push_cast; rfl
    omega
  have hA' : A < 2 ^ k := by
    have : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
    omega
  subst hC'
  rw [← Nat.shiftLeft_eq, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hA', Nat.shiftLeft_eq]
  push_cast
  omega

theorem or_repr_mul' {w : Nat} {a c M : Int} (hM : pow2 M = true) (ha : 0 ≤ a ∧ a < M)
    (hc : 0 ≤ c) (hlt : c * M + a < 2 ^ w) :
    Wrd.or (Wrd.repr w (c * M)) (Wrd.repr w a) = Wrd.repr w (c * M + a) := by
  rw [Wrd.or, BitVec.or_comm]; exact or_repr_mul hM ha hc hlt


theorem zeroExt_repr {w : Nat} {n : Int} (h0 : 0 < n) (hn : n ≤ w) (x : Int) :
    Wrd.zeroExt n (Wrd.repr w x) = Wrd.repr w (x % 2 ^ n.toNat) := by
  simp only [Wrd.zeroExt, show ¬ n ≤ 0 by omega, if_false, Wrd.unsigned, zmod, twoPowerNat]
  have h2 : (0 : Int) < 2 ^ n.toNat := by have := Nat.two_pow_pos n.toNat; exact_mod_cast this
  rw [Int.fmod_eq_emod_of_nonneg _ (by omega)]
  simp only [Wrd.repr, BitVec.toNat_ofInt]
  have h2w : (0 : Int) < 2 ^ w := by have := Nat.two_pow_pos w; exact_mod_cast this
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  obtain ⟨d, hd⟩ : ∃ d, w = n.toNat + d := ⟨w - n.toNat, by omega⟩
  rw [hd, Int.pow_add, Int.emod_emod_of_dvd _ (Int.dvd_mul_right _ _)]

theorem zmod_unsigned_repr {w : Nat} {n : Nat} (hn : n ≤ w) (x : Int) :
    zmod (Wrd.unsigned (Wrd.repr w x)) (twoPowerNat n) = x % 2 ^ n := by
  simp only [Wrd.unsigned, zmod, twoPowerNat]
  have h2 : (0 : Int) < 2 ^ n := by have := Nat.two_pow_pos n; exact_mod_cast this
  rw [Int.fmod_eq_emod_of_nonneg _ (by omega)]
  simp only [Wrd.repr, BitVec.toNat_ofInt]
  have h2w : (0 : Int) < 2 ^ w := by have := Nat.two_pow_pos w; exact_mod_cast this
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  obtain ⟨d, hd⟩ : ∃ d, w = n + d := ⟨w - n, by omega⟩
  rw [hd, Int.pow_add, Int.emod_emod_of_dvd _ (Int.dvd_mul_right _ _)]

theorem signExt_repr {w : Nat} {n : Int} (h0 : 0 < n) (hn : n ≤ w) {x : Int}
    (hx : SR n.toNat x) : Wrd.signExt n (Wrd.repr w x) = Wrd.repr w x := by
  have hv := zmod_unsigned_repr (w := w) (n := n.toNat) (by omega) x
  have e := two_pow_pred (w := n.toNat) (by omega)
  push_cast at e
  have hd : zdiv (twoPowerNat n.toNat) 2 = 2 ^ (n.toNat - 1) := by
    simp only [zdiv, twoPowerNat]
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide), e]; omega
  simp only [Wrd.signExt, show ¬ n ≤ 0 by omega, if_false]
  rw [hv, hd]
  simp only [twoPowerNat]
  rw [e]
  have hx1 : -(2 : Int) ^ (n.toNat - 1) ≤ x := hx.1
  have hx2 : x < (2 : Int) ^ (n.toNat - 1) := hx.2
  clear hv hd e hx
  generalize (2 : Int) ^ (n.toNat - 1) = P at *
  have hP : 0 < P := by omega
  rcases Int.lt_or_le x 0 with hneg | hpos
  · have hm : x % (2 * P) = x + 2 * P := by
      rw [← Int.add_mul_emod_self_right x 1 (2 * P), Int.one_mul]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm, if_pos (by omega)]; congr 1; omega
  · rw [Int.emod_eq_of_lt hpos (by omega), if_neg (by omega)]

theorem shr_repr {w : Nat} {x s : Int} (hw : 0 < w) (hx : SR w x) (hs : 0 ≤ s ∧ s < w) :
    Wrd.shr (Wrd.repr w x) (Wrd.repr w s) = Wrd.repr w (x / 2 ^ s.toNat) := by
  have hs' : (Wrd.repr w s).toNat = s.toNat := by
    have := toNat_repr (w := w) (x := s) ⟨hs.1, by
      have : (w : Int) < 2 ^ w := by exact_mod_cast Nat.lt_two_pow_self
      omega⟩
    omega
  simp only [Wrd.shr, hs', show ¬ s.toNat ≥ w by omega, if_false]
  have h2 : (0 : Int) < 2 ^ s.toNat := by have := Nat.two_pow_pos s.toNat; exact_mod_cast this
  have e := two_pow_pred hw
  have hq : SR w (x / 2 ^ s.toNat) := by
    obtain ⟨h1, h3⟩ := hx
    constructor
    · rcases Int.lt_or_le x 0 with hn | hp
      · have h4 : x * 2 ^ s.toNat ≤ x * 1 :=
          Int.mul_le_mul_of_nonpos_left (Int.le_of_lt hn) (show (1 : Int) ≤ 2 ^ s.toNat by omega)
        have := (Int.le_ediv_iff_mul_le h2).2 (by simpa using h4)
        omega
      · have := Int.ediv_nonneg hp (Int.le_of_lt h2); omega
    · rcases Int.lt_or_le x 0 with hn | hp
      · have : x / 2 ^ s.toNat < 0 := Int.ediv_neg_of_neg_of_pos hn h2; omega
      · have := Int.ediv_le_self (2 ^ s.toNat) hp; omega
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight]
  have := signed_repr hw hx
  have hq' := signed_repr hw hq
  simp only [Wrd.signed] at this hq'
  rw [this, hq', Int.shiftRight_eq_div_pow]
  push_cast; rfl

theorem ofInts_repr {x : Int} (h : SR 32 x) : Ptrofs.ofInts (Wrd.repr 32 x) = Ptrofs.repr x := by
  simp only [Ptrofs.ofInts, signed_repr (by decide) h, Ptrofs.repr]

theorem ofInt_repr {x : Int} (h : UR 32 x) : Ptrofs.ofInt (Wrd.repr 32 x) = Ptrofs.repr x := by
  simp only [Ptrofs.ofInt, unsigned_repr h, Ptrofs.repr]

theorem ofIntu_repr {x : Int} (h : UR 32 x) : Ptrofs.ofIntu (Wrd.repr 32 x) = Ptrofs.repr x :=
  ofInt_repr h

theorem ofInt64_repr {x : Int} (h : UR 64 x) : Ptrofs.ofInt64 (Wrd.repr 64 x) = Ptrofs.repr x := by
  simp only [Ptrofs.ofInt64, unsigned_repr h, Ptrofs.repr]

theorem ptrofs_unsigned_repr {x : Int} (h : UR 64 x) : Ptrofs.unsigned (Ptrofs.repr x) = x :=
  unsigned_repr h

theorem ptrofsOfInt_signed (n : Wrd 32) : ptrofsOfInt .Signed n = Ptrofs.ofInts n := rfl
theorem ptrofsOfInt_unsigned (n : Wrd 32) : ptrofsOfInt .Unsigned n = Ptrofs.ofIntu n := rfl

theorem ptrofs_add_repr (x y : Int) :
    Ptrofs.add (Ptrofs.repr x) (Ptrofs.repr y) = Ptrofs.repr (x + y) := add_repr x y
theorem ptrofs_mul_repr (x y : Int) :
    Ptrofs.mul (Ptrofs.repr x) (Ptrofs.repr y) = Ptrofs.repr (x * y) := mul_repr x y

theorem ptrofs_add_add_repr (p : Ptrofs) (x y : Int) :
    Ptrofs.add (Ptrofs.add p (Ptrofs.repr x)) (Ptrofs.repr y) = Ptrofs.add p (Ptrofs.repr (x + y)) := by
  simp only [Ptrofs.add, Wrd.add, Ptrofs.repr, Wrd.repr, BitVec.ofInt_add, BitVec.add_assoc]

theorem ptrofs_repr_unsigned (p : Ptrofs) : Ptrofs.repr (Ptrofs.unsigned p) = p := by
  simp only [Ptrofs.repr, Ptrofs.unsigned, Wrd.repr, Wrd.unsigned]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  have := p.isLt
  omega

/-- The truth value of an `unsigned long` test. -/
theorem boolVal_long {x : Int} (sg : Signedness) (a : Attr) (m : Mem) (h : UR 64 x) :
    boolVal (.Vlong (Wrd.repr 64 x)) (.Tlong sg a) m = some (decide (x ≠ 0)) := by
  have e := eq_repr_u (w := 64) h (y := 0) ⟨by decide, by decide⟩
  simp only [Wrd.eq] at e
  show (some (!(Wrd.repr 64 x == 0)) : Option Bool) = _
  rw [show (Wrd.repr 64 x == 0) = (Wrd.repr 64 x == Wrd.repr 64 0) from rfl, e]
  by_cases hx : x = 0 <;> simp [hx]

/-- The truth value of an `int`/`unsigned` test. -/
theorem boolVal_int {x : Int} (sg : Signedness) (a : Attr) (m : Mem)
    (h : UR 32 x) : boolVal (.Vint (Wrd.repr 32 x)) (.Tint .I32 sg a) m = some (decide (x ≠ 0)) := by
  have e := eq_repr_u (w := 32) h (y := 0) ⟨by decide, by decide⟩
  simp only [Wrd.eq] at e
  show (some (!(Wrd.repr 32 x == 0)) : Option Bool) = _
  rw [show (Wrd.repr 32 x == 0) = (Wrd.repr 32 x == Wrd.repr 32 0) from rfl, e]
  by_cases hx : x = 0 <;> simp [hx]

theorem emod_small {x m : Int} (h0 : 0 ≤ x) (h : x < m) : x % m = x := Int.emod_eq_of_lt h0 h

theorem one_repr {w : Nat} : (1 : Wrd w) = Wrd.repr w 1 := rfl
theorem zero_repr {w : Nat} : (0 : Wrd w) = Wrd.repr w 0 := rfl

attribute [csp_int_simp] unsigned_repr signed_repr eq_repr_u eq_repr_s ltu_repr lt_repr
  not_decide_lt not_decide_eq add_repr sub_repr mul_repr neg_repr divu_repr modu_repr divs_repr
  mods_repr shru_repr shl_repr shr_repr and_repr_mask and_repr_mask' or_repr_mul or_repr_mul'
  castIntLong_u castIntLong_s repr_unsigned_repr zeroExt_repr signExt_repr ofInts_repr ofInt_repr
  ofIntu_repr ofInt64_repr ptrofs_unsigned_repr ptrofs_add_repr ptrofs_mul_repr one_repr zero_repr emod_small
  ptrofsOfInt_signed ptrofsOfInt_unsigned ptrofs_add_add_repr

/-! ## Signed division and remainder as C operations (track `csd-wp3`) -/

/-- The C operations `/` and `%` on `int` are defined when the divisor is neither `0` nor `-1`
(the only overflow, `INT_MIN / -1`, is then excluded). -/
theorem repr32_ne {y z : Int} (hy : SR 32 y) (hz : SR 32 z) (h : y ≠ z) : (Wrd.repr 32 y == Wrd.repr 32 z) = false := by
  cases hb : (Wrd.repr 32 y == Wrd.repr 32 z)
  · rfl
  · exact absurd (repr_inj_s (by decide) hy hz (eq_of_beq hb)) h

theorem semMod_int32 (ce : CompositeEnv) (m : Mem) {x y : Int} (hy : SR 32 y)
    (hy0 : y ≠ 0) (hy1 : y ≠ -1) :
    semBinaryOperation ce .Omod (.Vint (Wrd.repr 32 x)) (.Tint .I32 .Signed noattr)
      (.Vint (Wrd.repr 32 y)) (.Tint .I32 .Signed noattr) m =
      some (.Vint (Wrd.mods (Wrd.repr 32 x) (Wrd.repr 32 y))) := by
  have h0 : (Wrd.repr 32 y == 0) = false := repr32_ne hy (z := 0) (by decide) hy0
  have h1 : (Wrd.repr 32 y == Wrd.mone) = false := repr32_ne hy (z := -1) (by decide) hy1
  show (if (Wrd.repr 32 y == 0 || (Wrd.repr 32 x == Wrd.repr 32 (Wrd.minSigned 32) && Wrd.repr 32 y == Wrd.mone)) then none else some (Val.Vint (Wrd.mods (Wrd.repr 32 x) (Wrd.repr 32 y)))) = _
  rw [h0, h1]; simp

theorem semDiv_int32 (ce : CompositeEnv) (m : Mem) {x y : Int} (hy : SR 32 y)
    (hy0 : y ≠ 0) (hy1 : y ≠ -1) :
    semBinaryOperation ce .Odiv (.Vint (Wrd.repr 32 x)) (.Tint .I32 .Signed noattr)
      (.Vint (Wrd.repr 32 y)) (.Tint .I32 .Signed noattr) m =
      some (.Vint (Wrd.divs (Wrd.repr 32 x) (Wrd.repr 32 y))) := by
  have h0 : (Wrd.repr 32 y == 0) = false := repr32_ne hy (z := 0) (by decide) hy0
  have h1 : (Wrd.repr 32 y == Wrd.mone) = false := repr32_ne hy (z := -1) (by decide) hy1
  show (if (Wrd.repr 32 y == 0 || (Wrd.repr 32 x == Wrd.repr 32 (Wrd.minSigned 32) && Wrd.repr 32 y == Wrd.mone)) then none else some (Val.Vint (Wrd.divs (Wrd.repr 32 x) (Wrd.repr 32 y)))) = _
  rw [h0, h1]; simp

end WP
end CsemDirect
end SafeCompCert
