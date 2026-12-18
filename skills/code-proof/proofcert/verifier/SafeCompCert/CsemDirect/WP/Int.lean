/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.Cop

/-!
# `CsemWP`, part 9: machine integers of C programs

Lemmas relating the 32-bit `int` operations of `Cop` (on `Wrd 32 = BitVec 32`) and the 64-bit
pointer offsets (`Ptrofs`) to mathematical integers, under range hypotheses: `signed_repr32`,
`lt_repr32`, `eq_repr32`, `ne/le/ge/gt_repr32`, `cmp_repr32`, `add_repr`, `sub_repr`, `mul_repr`, `unsigned_index` (the byte offset
of `a[i]` for an `int *a`), `boolVal_ofBool`.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open CompCert

/-- `int` range. -/
abbrev InInt (z : Int) : Prop := -2147483648 ≤ z ∧ z ≤ 2147483647

theorem signed_repr32 {z : Int} (h : InInt z) : Wrd.signed (Wrd.repr 32 z) = z := by
  obtain ⟨h1, h2⟩ := h
  simp only [Wrd.signed, Wrd.repr, BitVec.toInt_ofInt]
  unfold Int.bmod
  simp only
  split <;> omega

theorem lt_repr32 {x y : Int} (hx : InInt x) (hy : InInt y) :
    Wrd.lt (Wrd.repr 32 x) (Wrd.repr 32 y) = decide (x < y) := by
  simp only [Wrd.lt, signed_repr32 hx, signed_repr32 hy]

theorem repr32_inj {x y : Int} (hx : InInt x) (hy : InInt y)
    (h : Wrd.repr 32 x = Wrd.repr 32 y) : x = y := by
  have := congrArg Wrd.signed h
  rwa [signed_repr32 hx, signed_repr32 hy] at this

theorem eq_repr32 {x y : Int} (hx : InInt x) (hy : InInt y) :
    Wrd.eq (Wrd.repr 32 x) (Wrd.repr 32 y) = decide (x = y) := by
  simp only [Wrd.eq]
  by_cases h : x = y
  · subst h; simp
  · have : Wrd.repr 32 x ≠ Wrd.repr 32 y := fun h' => h (repr32_inj hx hy h')
    simp [this, h]

theorem ne_repr32 {x y : Int} (hx : InInt x) (hy : InInt y) :
    (!Wrd.eq (Wrd.repr 32 x) (Wrd.repr 32 y)) = decide (x ≠ y) := by
  rw [eq_repr32 hx hy]; by_cases h : x = y <;> simp [h]

/-- `x <= y` (`Wrd.cmp .Cle` unfolds to `!(lt y x)`). -/
theorem le_repr32 {x y : Int} (hx : InInt x) (hy : InInt y) :
    (!Wrd.lt (Wrd.repr 32 y) (Wrd.repr 32 x)) = decide (x ≤ y) := by
  rw [lt_repr32 hy hx]; by_cases h : x ≤ y <;> simp [h] <;> omega

/-- `x >= y` (`Wrd.cmp .Cge` unfolds to `!(lt x y)`). -/
theorem ge_repr32 {x y : Int} (hx : InInt x) (hy : InInt y) :
    (!Wrd.lt (Wrd.repr 32 x) (Wrd.repr 32 y)) = decide (y ≤ x) := by
  rw [lt_repr32 hx hy]; by_cases h : y ≤ x <;> simp [h] <;> omega

/-- `x > y` (`Wrd.cmp .Cgt` unfolds to `lt y x`). -/
theorem gt_repr32 {x y : Int} (hx : InInt x) (hy : InInt y) :
    Wrd.lt (Wrd.repr 32 y) (Wrd.repr 32 x) = decide (y < x) :=
  lt_repr32 hy hx

theorem cmp_repr32 {x y : Int} (hx : InInt x) (hy : InInt y) (c : Comparison) :
    Wrd.cmp c (Wrd.repr 32 x) (Wrd.repr 32 y) =
      match c with
      | .Ceq => decide (x = y) | .Cne => decide (x ≠ y) | .Clt => decide (x < y)
      | .Cle => decide (x ≤ y) | .Cgt => decide (y < x) | .Cge => decide (y ≤ x) := by
  cases c
  · exact eq_repr32 hx hy
  · exact ne_repr32 hx hy
  · exact lt_repr32 hx hy
  · exact le_repr32 hx hy
  · exact gt_repr32 hx hy
  · exact ge_repr32 hx hy

theorem add_repr {w : Nat} (x y : Int) :
    Wrd.add (Wrd.repr w x) (Wrd.repr w y) = Wrd.repr w (x + y) := by
  simp only [Wrd.add, Wrd.repr, BitVec.ofInt_add]

theorem sub_repr {w : Nat} (x y : Int) :
    Wrd.sub (Wrd.repr w x) (Wrd.repr w y) = Wrd.repr w (x - y) := by
  simp only [Wrd.sub, Wrd.repr, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
    BitVec.sub_eq_add_neg]

theorem add_one_repr32 (x : Int) : Wrd.add (Wrd.repr 32 x) 1 = Wrd.repr 32 (x + 1) := by
  rw [show (1 : Wrd 32) = Wrd.repr 32 1 from rfl, add_repr]

theorem sub_one_repr32 (x : Int) : Wrd.sub (Wrd.repr 32 x) 1 = Wrd.repr 32 (x - 1) := by
  rw [show (1 : Wrd 32) = Wrd.repr 32 1 from rfl, sub_repr]

theorem mul_repr {w : Nat} (x y : Int) :
    Wrd.mul (Wrd.repr w x) (Wrd.repr w y) = Wrd.repr w (x * y) := by
  simp only [Wrd.mul, Wrd.repr, BitVec.ofInt_mul]

theorem neg_repr {w : Nat} (x : Int) : Wrd.neg (Wrd.repr w x) = Wrd.repr w (-x) := by
  simp only [Wrd.neg, Wrd.repr, BitVec.ofInt_neg]

/-- The byte offset of `a[i]` for `int *a = (b, ofs)`, `0 ≤ i ≤ INT_MAX`, without wrap-around. -/
theorem unsigned_index (ofs : Ptrofs) {i : Int} (h0 : 0 ≤ i) (h1 : i ≤ 2147483647)
    (hb : Ptrofs.unsigned ofs + 4 * i < 18446744073709551616) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.ofInts (Wrd.repr 32 i)))) =
      Ptrofs.unsigned ofs + 4 * i := by
  simp only [Ptrofs.ofInts, signed_repr32 ⟨by omega, h1⟩]
  simp only [Ptrofs.unsigned, Wrd.unsigned, Ptrofs.add, Wrd.add, Ptrofs.mul, Wrd.mul, Ptrofs.repr,
    Wrd.repr] at hb ⊢
  rw [BitVec.toNat_add, BitVec.toNat_mul]
  simp only [BitVec.toNat_ofInt]
  have : ofs.toNat < 18446744073709551616 := ofs.isLt
  have h4 : ((4 : Int) % ↑(2 ^ 64 : Nat)).toNat = 4 := by decide
  have hi : (i % ↑(2 ^ 64 : Nat)).toNat = i.toNat := by
    rw [Int.emod_eq_of_lt h0 (by omega)]
  rw [h4, hi]
  omega

/-- The byte offset of a field. -/
theorem unsigned_add_small (ofs : Ptrofs) {d : Int} (h0 : 0 ≤ d)
    (hb : Ptrofs.unsigned ofs + d < 18446744073709551616) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr d)) = Ptrofs.unsigned ofs + d := by
  simp only [Ptrofs.unsigned, Wrd.unsigned, Ptrofs.add, Wrd.add, Ptrofs.repr, Wrd.repr] at hb ⊢
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofInt]
  have : ofs.toNat < 18446744073709551616 := ofs.isLt
  have hd : (d % ↑(2 ^ 64 : Nat)).toNat = d.toNat := by
    rw [Int.emod_eq_of_lt h0 (by omega)]
  rw [hd]
  omega

theorem unsigned_zero : Ptrofs.unsigned Ptrofs.zero = 0 := rfl

theorem boolVal_ofBool (b : Bool) (sg : Signedness) (a : Attr) (m : Mem) :
    boolVal (Val.ofBool b) (.Tint .I32 sg a) m = some b := by
  cases b <;> rfl

end WP
end CsemDirect
end SafeCompCert
