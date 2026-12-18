-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

/-
  Shared data lemmas (untrusted; nothing is trusted beyond `LHL/Core.lean`).
  Nothing here mentions
  `evalExpr`, `BigStep`, `Safe` or any other part of the semantics.  It is
  about the data the language computes on: `List Int` arrays, `Int`
  indices, `upd`, and the values of Core's operators.

  Namespace `LHL.Lib`.  Plain theorems, no attribute: each method puts the
  ones it wants into its own simp set (`attribute [hoare_simp_set] …`).

  * **Arrays.**  One normal form for an array read: `l[i]?.getD 0`, the
    value `evalExpr` returns for an in-bounds read (`LHL/Lib/Eval.lean`)
    and the form specifications use.  `set` (the store), the reads of
    `take`/`drop`/`replicate`/`append`/`reverse`/`map`, the aggregates
    `sum`/`count`/`take`/`drop`/`reverse`/`map` of a `set`, the one-step
    snoc of a prefix, the permutation of a swap, `Pairwise` by indices.
  * **`Int` indices.**  `(i + k).toNat` and friends with `0 ≤ i`, which
    `omega` cannot see through inside a read or a `set`.
  * **`upd`.**  Same, other, overwrite, commute, eta.
  * **Operators.**  Core's `IntBinOp`/`IntUnOp`/`IntCmpOp.apply` by
    case, and the value of every bit-vector operator, comparison and
    cast as an `Int` formula: `a % 2 ^ w` for the unsigned reading of
    `a`, `a.bmod (2 ^ w)` for the signed one.
-/

import LHL.Core

namespace LHL.Lib

/-! ## Arrays as `List Int` -/

section Arrays

variable {l l₁ l₂ : List Int} {i j n : Nat} {v w x : Int}

/-- A read after a store: the stored value at the stored index (if it was
    in bounds), the old value elsewhere. -/
theorem getD_set :
    (l.set i v)[j]?.getD 0 = if i = j ∧ i < l.length then v else l[j]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

theorem getD_set_self (h : i < l.length) : (l.set i v)[i]?.getD 0 = v := by
  simp [h]

theorem getD_set_ne (h : i ≠ j) : (l.set i v)[j]?.getD 0 = l[j]?.getD 0 := by
  simp [List.getElem?_set_ne h]

/-- `getD_set` with the `Int` indices `evalExpr` computes. -/
theorem getD_set_toNat {i j : Int} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (l.set i.toNat v)[j.toNat]?.getD 0 =
      if i = j ∧ i.toNat < l.length then v else l[j.toNat]?.getD 0 := by
  rw [getD_set]
  have : i.toNat = j.toNat ↔ i = j := by omega
  simp only [this]

theorem length_set : (l.set i v).length = l.length := List.length_set

/-- Storing the value already there changes nothing (in bounds or not). -/
theorem set_getD_self : l.set i (l[i]?.getD 0) = l := by
  by_cases h : i < l.length
  · simp [h]
  · exact List.set_eq_of_length_le (Nat.le_of_not_lt h)

theorem set_set_same : (l.set i v).set i w = l.set i w := List.set_set _

theorem set_comm (h : i ≠ j) : (l.set i v).set j w = (l.set j w).set i v :=
  List.set_comm _ _ h

theorem getD_of_le_length (h : l.length ≤ i) : l[i]?.getD 0 = 0 := by
  simp [List.getElem?_eq_none h]

theorem getD_eq_getElem (h : i < l.length) : l[i]?.getD 0 = l[i] := by
  simp [h]

theorem getElem_eq_getD (h : i < l.length) : l[i] = l[i]?.getD 0 := by
  simp [h]

/-- An in-bounds option read, in the normal form (rewrites the `match` of
    an evaluated array read). -/
theorem getElem?_eq_some_getD (h : i < l.length) : l[i]? = some (l[i]?.getD 0) := by
  simp [h]

theorem getD_mem (h : i < l.length) : l[i]?.getD 0 ∈ l := by
  simp [h]

theorem mem_iff_getD : x ∈ l ↔ ∃ i, i < l.length ∧ l[i]?.getD 0 = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, h, rfl⟩; exact ⟨i, h, by simp [h]⟩
  · rintro ⟨i, h, rfl⟩; exact ⟨i, h, by simp [h]⟩

/-- Two arrays of the same length with the same reads are equal. -/
theorem ext_getD (hlen : l₁.length = l₂.length)
    (h : ∀ i, i < l₁.length → l₁[i]?.getD 0 = l₂[i]?.getD 0) : l₁ = l₂ := by
  apply List.ext_getElem hlen
  intro i h₁ h₂
  have := h i h₁
  simpa [h₁, h₂] using this

theorem getD_nil : ([] : List Int)[i]?.getD 0 = 0 := rfl

theorem getD_cons_zero : (x :: l)[0]?.getD 0 = x := rfl

theorem getD_cons_succ : (x :: l)[i + 1]?.getD 0 = l[i]?.getD 0 := rfl

/-! ### Reads of the standard list operations -/

theorem getD_take : (l.take n)[i]?.getD 0 = if i < n then l[i]?.getD 0 else 0 := by
  rw [List.getElem?_take]; split <;> rfl

theorem getD_drop : (l.drop n)[i]?.getD 0 = l[n + i]?.getD 0 := by
  rw [List.getElem?_drop]

theorem getD_replicate : (List.replicate n v)[i]?.getD 0 = if i < n then v else 0 := by
  rw [List.getElem?_replicate]; split <;> rfl

theorem getD_append :
    (l₁ ++ l₂)[i]?.getD 0 = if i < l₁.length then l₁[i]?.getD 0 else l₂[i - l₁.length]?.getD 0 := by
  rw [List.getElem?_append]; split <;> rfl

theorem getD_reverse (h : i < l.length) : l.reverse[i]?.getD 0 = l[l.length - 1 - i]?.getD 0 := by
  rw [List.getElem?_reverse h]

theorem getD_map (f : Int → Int) :
    (l.map f)[i]?.getD 0 = if i < l.length then f (l[i]?.getD 0) else 0 := by
  rw [List.getElem?_map]
  by_cases h : i < l.length
  · simp [h]
  · simp [h]

/-! ### Aggregates of a store -/

theorem sum_set (h : i < l.length) : (l.set i v).sum = l.sum - l[i]?.getD 0 + v := by
  induction l generalizing i with
  | nil => simp at h
  | cons y t ih =>
      cases i with
      | zero => simp; omega
      | succ i =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
          simp only [List.set_cons_succ, List.sum_cons, ih h, getD_cons_succ]
          omega

theorem count_set (h : i < l.length) :
    (l.set i v).count x =
      l.count x - (if l[i]?.getD 0 = x then 1 else 0) + (if v = x then 1 else 0) := by
  rw [List.count_set h]
  simp [h, beq_iff_eq]

theorem take_set : (l.set i v).take n = (l.take n).set i v := List.take_set

theorem take_set_of_le (h : n ≤ i) : (l.set i v).take n = l.take n := List.take_set_of_le h

theorem drop_set_of_lt (h : i < n) : (l.set i v).drop n = l.drop n := List.drop_set_of_lt h

theorem drop_set_of_le (h : n ≤ i) : (l.set i v).drop n = (l.drop n).set (i - n) v := by
  rw [List.drop_set]; simp [Nat.not_lt.mpr h]

theorem reverse_set (h : i < l.length) :
    (l.set i v).reverse = l.reverse.set (l.length - 1 - i) v := by
  apply ext_getD (by simp)
  intro j hj
  simp only [List.length_reverse, List.length_set] at hj
  rw [getD_reverse (by simpa using hj), getD_set, getD_set, getD_reverse hj]
  simp only [List.length_set, List.length_reverse]
  by_cases hij : i = l.length - 1 - j
  · have : l.length - 1 - i = j := by omega
    simp [hij]; omega
  · have : l.length - 1 - i ≠ j := by omega
    simp [hij, this]

theorem map_set (f : Int → Int) : (l.set i v).map f = (l.map f).set i (f v) := List.map_set

/-! ### One more element of a prefix -/

theorem take_succ_getD (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]?.getD 0] := by
  rw [List.take_add_one]; simp [h]

theorem sum_take_succ (h : i < l.length) :
    (l.take (i + 1)).sum = (l.take i).sum + l[i]?.getD 0 := by
  rw [take_succ_getD h, List.sum_append]; simp

theorem count_take_succ (h : i < l.length) :
    (l.take (i + 1)).count x = (l.take i).count x + if l[i]?.getD 0 = x then 1 else 0 := by
  rw [take_succ_getD h, List.count_append]; simp [List.count_singleton, beq_iff_eq]

/-! ### Permutations and orders -/

/-- Swapping two in-bounds cells permutes the array. -/
theorem swap_perm (hi : i < l.length) (hj : j < l.length) :
    ((l.set i (l[j]?.getD 0)).set j (l[i]?.getD 0)).Perm l := by
  rw [getD_eq_getElem hi, getD_eq_getElem hj]
  exact List.set_set_perm hi hj

theorem pairwise_iff_getD {R : Int → Int → Prop} :
    l.Pairwise R ↔ ∀ i j, i < j → j < l.length → R (l[i]?.getD 0) (l[j]?.getD 0) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hij hj
    rw [getD_eq_getElem (Nat.lt_trans hij hj), getD_eq_getElem hj]
    exact h i j (Nat.lt_trans hij hj) hj hij
  · intro h i j hi hj hij
    have := h i j hij hj
    rwa [getD_eq_getElem hi, getD_eq_getElem hj] at this

end Arrays

/-! ## `Int` indices -/

section Indices

variable {i j : Int}

theorem toNat_add_nat (hi : 0 ≤ i) (k : Nat) : (i + k).toNat = i.toNat + k :=
  Int.toNat_add_nat hi k

theorem toNat_add_one (hi : 0 ≤ i) : (i + 1).toNat = i.toNat + 1 :=
  Int.toNat_add_nat hi 1

theorem toNat_add (hi : 0 ≤ i) (hj : 0 ≤ j) : (i + j).toNat = i.toNat + j.toNat := by
  omega

theorem toNat_sub_nat {k : Nat} (h : (k : Int) ≤ i) : (i - k).toNat = i.toNat - k := by
  omega

theorem toNat_sub_one (h : 0 < i) : (i - 1).toNat = i.toNat - 1 := by
  omega

theorem toNat_lt_iff {n : Nat} (hi : 0 ≤ i) : i.toNat < n ↔ i < n := Int.toNat_lt hi

theorem toNat_inj (hi : 0 ≤ i) (hj : 0 ≤ j) : i.toNat = j.toNat ↔ i = j := by
  omega

theorem toNat_natCast (n : Nat) : (n : Int).toNat = n := Int.toNat_natCast n

theorem natCast_toNat (hi : 0 ≤ i) : (i.toNat : Int) = i := Int.toNat_of_nonneg hi

end Indices

/-! ## Function update -/

section Upd

variable {α β : Type} [DecidableEq α] {f : α → β} {a b : α} {v w : β}

theorem upd_apply : upd f a v b = if b = a then v else f b := rfl

theorem upd_same : upd f a v a = v := by simp [upd]

theorem upd_other (h : b ≠ a) : upd f a v b = f b := by simp [upd, h]

theorem upd_upd_same : upd (upd f a v) a w = upd f a w := by
  funext c; by_cases h : c = a <;> simp [upd, h]

theorem upd_comm (h : a ≠ b) : upd (upd f a v) b w = upd (upd f b w) a v := by
  funext c
  by_cases hb : c = b
  · subst hb; simp [upd, Ne.symm h]
  · simp [upd, hb]

theorem upd_eta : upd f a (f a) = f := by
  funext c; by_cases h : c = a <;> simp [upd, h]

end Upd

/-! ## Integer operators -/

section IntOps

variable {a b : Int}

theorem intBinop_add : IntBinOp.add.apply a b = .ok (a + b) := rfl
theorem intBinop_sub : IntBinOp.sub.apply a b = .ok (a - b) := rfl
theorem intBinop_mul : IntBinOp.mul.apply a b = .ok (a * b) := rfl
theorem intBinop_div :
    IntBinOp.div.apply a b = if b = 0 then .error .divisionByZero else .ok (a / b) := rfl
theorem intBinop_mod :
    IntBinOp.mod.apply a b = if b = 0 then .error .moduloByZero else .ok (a % b) := rfl
theorem intUnop_neg : IntUnOp.neg.apply a = -a := rfl
theorem intCmp_eq : IntCmpOp.eq.apply a b = decide (a = b) := rfl
theorem intCmp_ne : IntCmpOp.ne.apply a b = decide (a ≠ b) := rfl
theorem intCmp_lt : IntCmpOp.lt.apply a b = decide (a < b) := rfl
theorem intCmp_le : IntCmpOp.le.apply a b = decide (a ≤ b) := rfl
theorem intCmp_gt : IntCmpOp.gt.apply a b = decide (a > b) := rfl
theorem intCmp_ge : IntCmpOp.ge.apply a b = decide (a ≥ b) := rfl

end IntOps

/-! ## Bit-vector values

`BV.ofVal w a` reads the value `a` as a `w`-bit vector; `BV.val`
reads a vector back as its unsigned value.  Every lemma gives the value
an operator computes on the readings of its operands: unsigned
`a % 2 ^ w`, signed `a.bmod (2 ^ w)` (in `[-2^(w-1), 2^(w-1))` for
`w > 0`).  Shift amounts are the unsigned reading of the right operand,
`(b % 2 ^ w).toNat`. -/

section BV

variable {w : Nat} {a b : Int}

theorem two_pow_pos (w : Nat) : (0 : Int) < 2 ^ w := by
  have := Nat.two_pow_pos w
  exact_mod_cast this

theorem val_ofVal : BV.val (BV.ofVal w a) = a % 2 ^ w := by
  simp only [BV.val, BV.ofVal, BitVec.toNat_ofInt]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := two_pow_pos w; push_cast; omega))]
  simp

private theorem toNat_ofVal : ((BV.ofVal w a).toNat : Int) = a % 2 ^ w := val_ofVal

/-- A shift amount: the unsigned reading of the right operand. -/
private theorem shift_ofVal : (BV.ofVal w b).toNat = (b % 2 ^ w).toNat := by
  rw [← toNat_ofVal, Int.toNat_natCast]

theorem val_nonneg (x : BitVec w) : 0 ≤ BV.val x := Int.natCast_nonneg _

theorem val_lt (x : BitVec w) : BV.val x < 2 ^ w := by
  have := x.isLt
  simp only [BV.val]
  exact_mod_cast this

/-- `Int.bmod_emod` at the modulus `2 ^ w`, written in `Int`. -/
theorem bmod_emod_two_pow (x : Int) : x.bmod (2 ^ w) % (2 : Int) ^ w = x % 2 ^ w := by
  have := @Int.bmod_emod x (2 ^ w); simpa using this

/-- The unsigned value of a vector is its signed value modulo `2 ^ w`. -/
theorem val_eq_toInt_emod (x : BitVec w) : BV.val x = x.toInt % 2 ^ w := by
  rw [BitVec.toInt_eq_toNat_bmod, bmod_emod_two_pow]
  exact (Int.emod_eq_of_lt (val_nonneg x) (val_lt x)).symm

theorem toInt_ofVal : (BV.ofVal w a).toInt = a.bmod (2 ^ w) := BitVec.toInt_ofInt a

theorem ofVal_val (x : BitVec w) : BV.ofVal w (BV.val x) = x := by
  simp [BV.ofVal, BV.val, BitVec.ofInt_natCast]

theorem ofVal_emod : BV.ofVal w (a % 2 ^ w) = BV.ofVal w a := by
  rw [← val_ofVal, ofVal_val]

theorem ofVal_eq_iff : BV.ofVal w a = BV.ofVal w b ↔ a % 2 ^ w = b % 2 ^ w := by
  constructor
  · intro h; rw [← val_ofVal, ← val_ofVal, h]
  · intro h; rw [← ofVal_emod, h, ofVal_emod]

theorem ofVal_eq_zero_iff : BV.ofVal w a = 0 ↔ a % 2 ^ w = 0 := by
  have : (0 : BitVec w) = BV.ofVal w 0 := by simp [BV.ofVal]
  rw [this, ofVal_eq_iff, Int.zero_emod]

/-- A value already in `[0, 2 ^ w)` reads back unchanged. -/
theorem val_ofVal_of_lt (h0 : 0 ≤ a) (h : a < 2 ^ w) : BV.val (BV.ofVal w a) = a := by
  rw [val_ofVal, Int.emod_eq_of_lt h0 h]

/-- A value already in `[-2^(w-1), 2^(w-1))` has itself as signed reading
    (stated with `2 * a` so that `w = 0` needs no case: then `a = 0`). -/
theorem toInt_ofVal_of_le (h0 : -(2 ^ w : Int) ≤ 2 * a) (h : 2 * a < 2 ^ w) :
    (BV.ofVal w a).toInt = a := by
  rw [toInt_ofVal]
  apply Int.bmod_eq_of_le
  · push_cast; omega
  · push_cast; omega

/-! ### Unary operators -/

theorem bvUnop_neg : BvUnOp.neg.apply w a = (-a) % 2 ^ w := by
  simp only [BvUnOp.apply]
  rw [val_eq_toInt_emod, BitVec.toInt_neg, bmod_emod_two_pow, toInt_ofVal, ← Int.zero_sub,
    Int.sub_emod, bmod_emod_two_pow, ← Int.sub_emod, Int.zero_sub]

theorem bvUnop_not : BvUnOp.not.apply w a = 2 ^ w - 1 - a % 2 ^ w := by
  simp only [BvUnOp.apply, BV.val, BitVec.toNat_not]
  have h := (BV.ofVal w a).isLt
  have hv : ((BV.ofVal w a).toNat : Int) = a % 2 ^ w := val_ofVal
  have hp : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  omega

/-! ### Binary operators -/

theorem bvBinop_add : BvBinOp.add.apply w a b = .ok ((a + b) % 2 ^ w) := by
  simp only [BvBinOp.apply]
  rw [val_eq_toInt_emod, BitVec.toInt_add, bmod_emod_two_pow, toInt_ofVal, toInt_ofVal]
  rw [Int.add_emod, bmod_emod_two_pow, bmod_emod_two_pow, ← Int.add_emod]

theorem bvBinop_sub : BvBinOp.sub.apply w a b = .ok ((a - b) % 2 ^ w) := by
  simp only [BvBinOp.apply]
  rw [val_eq_toInt_emod, BitVec.toInt_sub, bmod_emod_two_pow, toInt_ofVal, toInt_ofVal]
  rw [Int.sub_emod, bmod_emod_two_pow, bmod_emod_two_pow, ← Int.sub_emod]

theorem bvBinop_mul : BvBinOp.mul.apply w a b = .ok ((a * b) % 2 ^ w) := by
  simp only [BvBinOp.apply]
  rw [val_eq_toInt_emod, BitVec.toInt_mul, bmod_emod_two_pow, toInt_ofVal, toInt_ofVal]
  rw [Int.mul_emod, bmod_emod_two_pow, bmod_emod_two_pow, ← Int.mul_emod]

theorem bvBinop_udiv :
    BvBinOp.udiv.apply w a b =
      if b % 2 ^ w = 0 then .error .divisionByZero else .ok (a % 2 ^ w / (b % 2 ^ w)) := by
  simp only [BvBinOp.apply, ofVal_eq_zero_iff]
  split
  · rfl
  · simp only [BV.val, BitVec.udiv_eq, BitVec.toNat_udiv, Int.natCast_ediv]
    rw [← BV.val, ← BV.val, val_ofVal, val_ofVal]

theorem bvBinop_urem :
    BvBinOp.urem.apply w a b =
      if b % 2 ^ w = 0 then .error .moduloByZero else .ok (a % 2 ^ w % (b % 2 ^ w)) := by
  simp only [BvBinOp.apply, ofVal_eq_zero_iff]
  split
  · rfl
  · simp only [BV.val, BitVec.umod_eq, BitVec.toNat_umod, Int.natCast_emod]
    rw [← BV.val, ← BV.val, val_ofVal, val_ofVal]

theorem bvBinop_sdiv :
    BvBinOp.sdiv.apply w a b =
      if b % 2 ^ w = 0 then .error .divisionByZero
      else .ok ((a.bmod (2 ^ w)).tdiv (b.bmod (2 ^ w)) % 2 ^ w) := by
  simp only [BvBinOp.apply, ofVal_eq_zero_iff]
  split
  · rfl
  · rw [val_eq_toInt_emod, BitVec.toInt_sdiv, bmod_emod_two_pow, toInt_ofVal, toInt_ofVal]

theorem bvBinop_srem :
    BvBinOp.srem.apply w a b =
      if b % 2 ^ w = 0 then .error .moduloByZero
      else .ok ((a.bmod (2 ^ w)).tmod (b.bmod (2 ^ w)) % 2 ^ w) := by
  simp only [BvBinOp.apply, ofVal_eq_zero_iff]
  split
  · rfl
  · rw [val_eq_toInt_emod, BitVec.toInt_srem, toInt_ofVal, toInt_ofVal]

theorem bvBinop_and :
    BvBinOp.and.apply w a b = .ok (((a % 2 ^ w).toNat &&& (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BvBinOp.apply, BV.val, BitVec.toNat_and, BV.ofVal, BitVec.toNat_ofInt,
    Int.natCast_pow, Int.cast_ofNat_Int]

theorem bvBinop_or :
    BvBinOp.or.apply w a b = .ok (((a % 2 ^ w).toNat ||| (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BvBinOp.apply, BV.val, BitVec.toNat_or, BV.ofVal, BitVec.toNat_ofInt,
    Int.natCast_pow, Int.cast_ofNat_Int]

theorem bvBinop_xor :
    BvBinOp.xor.apply w a b = .ok (((a % 2 ^ w).toNat ^^^ (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BvBinOp.apply, BV.val, BitVec.toNat_xor, BV.ofVal, BitVec.toNat_ofInt,
    Int.natCast_pow, Int.cast_ofNat_Int]

/-- `and` with a mask of the `k ≤ w` low bits keeps the residue modulo
    `2 ^ k`. -/
theorem bvBinop_and_mask {k : Nat} (hk : k ≤ w) :
    BvBinOp.and.apply w a (2 ^ k - 1) = .ok (a % 2 ^ k) := by
  rw [bvBinop_and]
  have hpk : (2 : Int) ^ k ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact_mod_cast this
  have hk0 := two_pow_pos k
  have hmask : (((2 : Int) ^ k - 1) % 2 ^ w).toNat = 2 ^ k - 1 := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have : ((2 : Int) ^ k - 1) = ((2 ^ k - 1 : Nat) : Int) := by
      have := Nat.two_pow_pos k
      push_cast [Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt this)]; rfl
    rw [this, Int.toNat_natCast]
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
  congr 1
  have hdvd : (2 : Int) ^ k ∣ 2 ^ w := by
    have := Nat.pow_dvd_pow 2 hk
    exact_mod_cast Int.natCast_dvd_natCast.mpr this
  have h1 : 0 ≤ a % 2 ^ w := Int.emod_nonneg _ (by omega)
  rw [Int.natCast_emod, Int.toNat_of_nonneg h1]
  simp only [Int.natCast_pow, Int.cast_ofNat_Int]
  exact Int.emod_emod_of_dvd a hdvd

theorem bvBinop_shl :
    BvBinOp.shl.apply w a b = .ok (a * 2 ^ (b % 2 ^ w).toNat % 2 ^ w) := by
  simp only [BvBinOp.apply, BV.val, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [shift_ofVal (b := b), Int.natCast_emod, Int.natCast_mul, toNat_ofVal, Int.natCast_pow,
    Int.natCast_pow, Int.cast_ofNat_Int, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem bvBinop_lshr :
    BvBinOp.lshr.apply w a b = .ok (a % 2 ^ w / 2 ^ (b % 2 ^ w).toNat) := by
  simp only [BvBinOp.apply, BV.val, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [shift_ofVal (b := b), Int.natCast_ediv, toNat_ofVal, Int.natCast_pow, Int.cast_ofNat_Int]

theorem bvBinop_ashr :
    BvBinOp.ashr.apply w a b = .ok (a.bmod (2 ^ w) / 2 ^ (b % 2 ^ w).toNat % 2 ^ w) := by
  simp only [BvBinOp.apply]
  rw [val_eq_toInt_emod, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, toInt_ofVal,
    shift_ofVal, Int.natCast_pow, Int.cast_ofNat_Int]

/-! ### Comparisons -/

theorem bvCmp_eq : BvCmpOp.eq.apply w a b = decide (a % 2 ^ w = b % 2 ^ w) := by
  simp only [BvCmpOp.apply, ofVal_eq_iff]

theorem bvCmp_ne : BvCmpOp.ne.apply w a b = decide (a % 2 ^ w ≠ b % 2 ^ w) := by
  simp only [BvCmpOp.apply, ne_eq, ofVal_eq_iff]

private theorem ult_ofVal :
    (BV.ofVal w a).ult (BV.ofVal w b) = decide (a % 2 ^ w < b % 2 ^ w) := by
  rw [Bool.eq_iff_iff, BitVec.ult_iff_lt, BitVec.lt_def, decide_eq_true_iff, ← val_ofVal,
    ← val_ofVal, BV.val, BV.val]
  exact Int.ofNat_lt.symm

private theorem ule_ofVal :
    (BV.ofVal w a).ule (BV.ofVal w b) = decide (a % 2 ^ w ≤ b % 2 ^ w) := by
  rw [Bool.eq_iff_iff, BitVec.ule_iff_le, BitVec.le_def, decide_eq_true_iff, ← val_ofVal,
    ← val_ofVal, BV.val, BV.val]
  exact Int.ofNat_le.symm

private theorem slt_ofVal :
    (BV.ofVal w a).slt (BV.ofVal w b) = decide (a.bmod (2 ^ w) < b.bmod (2 ^ w)) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, decide_eq_true_iff, toInt_ofVal, toInt_ofVal]

private theorem sle_ofVal :
    (BV.ofVal w a).sle (BV.ofVal w b) = decide (a.bmod (2 ^ w) ≤ b.bmod (2 ^ w)) := by
  rw [Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, decide_eq_true_iff, toInt_ofVal, toInt_ofVal]

theorem bvCmp_ult : BvCmpOp.ult.apply w a b = decide (a % 2 ^ w < b % 2 ^ w) := ult_ofVal
theorem bvCmp_ule : BvCmpOp.ule.apply w a b = decide (a % 2 ^ w ≤ b % 2 ^ w) := ule_ofVal
theorem bvCmp_ugt : BvCmpOp.ugt.apply w a b = decide (b % 2 ^ w < a % 2 ^ w) := ult_ofVal
theorem bvCmp_uge : BvCmpOp.uge.apply w a b = decide (b % 2 ^ w ≤ a % 2 ^ w) := ule_ofVal
theorem bvCmp_slt : BvCmpOp.slt.apply w a b = decide (a.bmod (2 ^ w) < b.bmod (2 ^ w)) := slt_ofVal
theorem bvCmp_sle : BvCmpOp.sle.apply w a b = decide (a.bmod (2 ^ w) ≤ b.bmod (2 ^ w)) := sle_ofVal
theorem bvCmp_sgt : BvCmpOp.sgt.apply w a b = decide (b.bmod (2 ^ w) < a.bmod (2 ^ w)) := slt_ofVal
theorem bvCmp_sge : BvCmpOp.sge.apply w a b = decide (b.bmod (2 ^ w) ≤ a.bmod (2 ^ w)) := sle_ofVal

end BV

end LHL.Lib
