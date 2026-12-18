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
Written from 2026-09-26 to 2026-11-11 (dates of the history of this file in the development repository).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.CopInjectProof
import Std.Tactic.BVDecide

/-!
# Pointer-operation injection

This file discharges the pointer-specific boundary left by `CopInjectProof`.
-/

namespace CompCert

private theorem semAddPtrInt_inject
    {f : MemInj} {cenv : CompositeEnv} {ty : CType} {si : Signedness}
    {v₁ tv₁ v₂ tv₂ r : Val}
    (hsem : semAddPtrInt cenv ty si v₁ v₂ = some r)
    (hv₁ : Val.Inject f v₁ tv₁) (hv₂ : Val.Inject f v₂ tv₂) :
    ∃ tr, semAddPtrInt cenv ty si tv₁ tv₂ = some tr ∧ Val.Inject f r tr := by
  cases hv₁ <;> cases hv₂ <;> simp_all [semAddPtrInt]
  all_goals
    first
    | grind [Val.inject_of_eq_nonptr]
    | rw [← hsem]
      exact Val.offsetPtr_inject _
        (Val.Inject.ptr _ _ _ _ _ ‹f _ = some _› rfl)

private theorem semAddPtrLong_inject
    {f : MemInj} {cenv : CompositeEnv} {ty : CType}
    {v₁ tv₁ v₂ tv₂ r : Val}
    (hsem : semAddPtrLong cenv ty v₁ v₂ = some r)
    (hv₁ : Val.Inject f v₁ tv₁) (hv₂ : Val.Inject f v₂ tv₂) :
    ∃ tr, semAddPtrLong cenv ty tv₁ tv₂ = some tr ∧ Val.Inject f r tr := by
  cases hv₁ <;> cases hv₂ <;> simp_all [semAddPtrLong]
  all_goals
    first
    | grind [Val.inject_of_eq_nonptr]
    | rw [← hsem]
      exact Val.offsetPtr_inject _
        (Val.Inject.ptr _ _ _ _ _ ‹f _ = some _› rfl)

private theorem semBinarith_inject_local
    {f : MemInj} {m₁ m₂ : Mem} (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂)
    (semInt : Signedness → I32 → I32 → Option Val)
    (semLong : Signedness → I64 → I64 → Option Val)
    (semFloat : CFloat → CFloat → Option Val)
    (semSingle : CFloat32 → CFloat32 → Option Val)
    {v₁ tv₁ v₂ tv₂ : Val} {ty₁ ty₂ : CType} {r : Val}
    (houtI : ∀ sg x y r, semInt sg x y = some r → Val.Inject f r r)
    (houtL : ∀ sg x y r, semLong sg x y = some r → Val.Inject f r r)
    (houtF : ∀ x y r, semFloat x y = some r → Val.Inject f r r)
    (houtS : ∀ x y r, semSingle x y = some r → Val.Inject f r r)
    (hsem : semBinarith semInt semLong semFloat semSingle v₁ ty₁ v₂ ty₂ m₁ = some r)
    (hv₁ : Val.Inject f v₁ tv₁) (hv₂ : Val.Inject f v₂ tv₂) :
    ∃ tr, semBinarith semInt semLong semFloat semSingle tv₁ ty₁ tv₂ ty₂ m₂ = some tr ∧
      Val.Inject f r tr := by
  unfold semBinarith at hsem ⊢
  cases hs₁ : semCast v₁ ty₁ (binarithType (classifyBinarith ty₁ ty₂)) m₁ <;>
    cases hs₂ : semCast v₂ ty₂ (binarithType (classifyBinarith ty₁ ty₂)) m₁ <;>
    simp only [hs₁, hs₂, reduceCtorEq] at hsem
  obtain ⟨tx₁, ht₁, hi₁⟩ := semCast_inject hwf hi hs₁ hv₁
  obtain ⟨tx₂, ht₂, hi₂⟩ := semCast_inject hwf hi hs₂ hv₂
  simp only [ht₁, ht₂]
  cases hc : classifyBinarith ty₁ ty₂ <;> simp only [hc, reduceCtorEq] at hsem ⊢ <;>
    split at hsem <;> (try cases hsem) <;> cases hi₁ <;> cases hi₂
  all_goals
    first
    | exact ⟨_, hsem, houtI _ _ _ _ hsem⟩
    | exact ⟨_, hsem, houtL _ _ _ _ hsem⟩
    | exact ⟨_, hsem, houtF _ _ _ hsem⟩
    | exact ⟨_, hsem, houtS _ _ _ hsem⟩

private theorem semAdd_inject
    {f : MemInj} {m₁ m₂ : Mem} (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂)
    {cenv : CompositeEnv} {v₁ tv₁ v₂ tv₂ r : Val} {ty₁ ty₂ : CType}
    (hsem : semAdd cenv v₁ ty₁ v₂ ty₂ m₁ = some r)
    (hv₁ : Val.Inject f v₁ tv₁) (hv₂ : Val.Inject f v₂ tv₂) :
    ∃ tr, semAdd cenv tv₁ ty₁ tv₂ ty₂ m₂ = some tr ∧ Val.Inject f r tr := by
  unfold semAdd at hsem ⊢
  cases hc : classifyAdd ty₁ ty₂ <;> simp only [hc] at hsem ⊢
  · exact semAddPtrInt_inject hsem hv₁ hv₂
  · exact semAddPtrLong_inject hsem hv₁ hv₂
  · exact semAddPtrInt_inject hsem hv₂ hv₁
  · exact semAddPtrLong_inject hsem hv₂ hv₁
  · exact semBinarith_inject_local hwf hi _ _ _ _
      (by intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr])
      (by intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr])
      (by intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr])
      (by intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr]) hsem hv₁ hv₂

theorem Ptrofs.sub_shifted (a b d : Ptrofs) :
    Ptrofs.sub (Ptrofs.add a d) (Ptrofs.add b d) = Ptrofs.sub a b := by
  unfold Ptrofs.sub Ptrofs.add Wrd.sub Wrd.add
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.sub_eq_add_neg]
  simp only [BitVec.add_assoc]
  rw [show d + (-b + -d) = -b by
    rw [← BitVec.add_assoc, show d + -b = -b + d by ac_rfl,
      BitVec.add_assoc]
    rw [BitVec.add_right_neg, BitVec.add_zero]]

private theorem semSubPtrInt_inject
    {f : MemInj} {cenv : CompositeEnv} {ty : CType} {si : Signedness}
    {v₁ tv₁ v₂ tv₂ r : Val}
    (hsem : (match v₁, v₂ with
      | .Vptr b ofs, .Vint n =>
          some (.Vptr b (Ptrofs.sub ofs
            (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) (ptrofsOfInt si n))))
      | .Vint n₁, .Vint n₂ => if Archi.ptr64 then none else
          some (.Vint (Wrd.sub n₁ (Wrd.mul (Wrd.repr 32 (sizeof cenv ty)) n₂)))
      | .Vlong n₁, .Vint n₂ => if Archi.ptr64 then
          some (.Vlong (Wrd.sub n₁
            (Wrd.mul (Wrd.repr 64 (sizeof cenv ty)) (castIntLong si n₂)))) else none
      | _, _ => none) = some r)
    (hv₁ : Val.Inject f v₁ tv₁) (hv₂ : Val.Inject f v₂ tv₂) :
    ∃ tr, (match tv₁, tv₂ with
      | .Vptr b ofs, .Vint n =>
          some (.Vptr b (Ptrofs.sub ofs
            (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) (ptrofsOfInt si n))))
      | .Vint n₁, .Vint n₂ => if Archi.ptr64 then none else
          some (.Vint (Wrd.sub n₁ (Wrd.mul (Wrd.repr 32 (sizeof cenv ty)) n₂)))
      | .Vlong n₁, .Vint n₂ => if Archi.ptr64 then
          some (.Vlong (Wrd.sub n₁
            (Wrd.mul (Wrd.repr 64 (sizeof cenv ty)) (castIntLong si n₂)))) else none
      | _, _ => none) = some tr ∧ Val.Inject f r tr := by
  cases hv₁ <;> cases hv₂ <;> simp_all
  all_goals
    first
    | grind [Val.inject_of_eq_nonptr]
    | rw [← hsem]
      simpa only [Val.offsetPtr, Ptrofs.sub, Wrd.sub, Ptrofs.add, Wrd.add,
        Ptrofs.neg, Wrd.neg,
        BitVec.sub_eq_add_neg]
        using Val.offsetPtr_inject
          (Ptrofs.neg (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) (ptrofsOfInt si _)))
          (Val.Inject.ptr _ _ _ _ _ ‹f _ = some _› rfl)

private theorem semSubPtrLong_inject
    {f : MemInj} {cenv : CompositeEnv} {ty : CType}
    {v₁ tv₁ v₂ tv₂ r : Val}
    (hsem : (match v₁, v₂ with
      | .Vptr b ofs, .Vlong n => some (.Vptr b (Ptrofs.sub ofs
          (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) (Ptrofs.ofInt64 n))))
      | .Vint n₁, .Vlong n₂ => if Archi.ptr64 then none else some (.Vint
          (Wrd.sub n₁ (Wrd.mul (Wrd.repr 32 (sizeof cenv ty)) (Wrd.repr 32 (Wrd.unsigned n₂)))))
      | .Vlong n₁, .Vlong n₂ => if Archi.ptr64 then some (.Vlong
          (Wrd.sub n₁ (Wrd.mul (Wrd.repr 64 (sizeof cenv ty)) n₂))) else none
      | _, _ => none) = some r)
    (hv₁ : Val.Inject f v₁ tv₁) (hv₂ : Val.Inject f v₂ tv₂) :
    ∃ tr, (match tv₁, tv₂ with
      | .Vptr b ofs, .Vlong n => some (.Vptr b (Ptrofs.sub ofs
          (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) (Ptrofs.ofInt64 n))))
      | .Vint n₁, .Vlong n₂ => if Archi.ptr64 then none else some (.Vint
          (Wrd.sub n₁ (Wrd.mul (Wrd.repr 32 (sizeof cenv ty)) (Wrd.repr 32 (Wrd.unsigned n₂)))))
      | .Vlong n₁, .Vlong n₂ => if Archi.ptr64 then some (.Vlong
          (Wrd.sub n₁ (Wrd.mul (Wrd.repr 64 (sizeof cenv ty)) n₂))) else none
      | _, _ => none) = some tr ∧ Val.Inject f r tr := by
  cases hv₁ <;> cases hv₂ <;> simp_all
  all_goals
    first
    | grind [Val.inject_of_eq_nonptr]
    | rw [← hsem]
      simpa only [Val.offsetPtr, Ptrofs.sub, Wrd.sub, Ptrofs.add, Wrd.add,
        Ptrofs.neg, Wrd.neg,
        BitVec.sub_eq_add_neg]
        using Val.offsetPtr_inject
          (Ptrofs.neg (Ptrofs.mul (Ptrofs.repr (sizeof cenv ty)) (Ptrofs.ofInt64 _)))
          (Val.Inject.ptr _ _ _ _ _ ‹f _ = some _› rfl)

private theorem semSub_inject
    {f : MemInj} {m₁ m₂ : Mem} (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂)
    {cenv : CompositeEnv} {v₁ tv₁ v₂ tv₂ r : Val} {ty₁ ty₂ : CType}
    (hsem : semSub cenv v₁ ty₁ v₂ ty₂ m₁ = some r)
    (hv₁ : Val.Inject f v₁ tv₁) (hv₂ : Val.Inject f v₂ tv₂) :
    ∃ tr, semSub cenv tv₁ ty₁ tv₂ ty₂ m₂ = some tr ∧ Val.Inject f r tr := by
  unfold semSub at hsem ⊢
  cases hc : classifySub ty₁ ty₂ <;> simp only [hc] at hsem ⊢
  · exact semSubPtrInt_inject hsem hv₁ hv₂
  · cases hv₁ <;> cases hv₂ <;>
      simp_all [Ptrofs.sub_shifted, Val.Vptrofs, Archi.ptr64]
    all_goals grind [Val.inject_of_eq_nonptr]
  · exact semSubPtrLong_inject hsem hv₁ hv₂
  · exact semBinarith_inject_local hwf hi _ _ _ _
      (by intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr])
      (by intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr])
      (by intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr])
      (by intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr]) hsem hv₁ hv₂

private theorem weakAddress_inject {f : MemInj} {m₁ m₂ : Mem}
    (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂)
    {b₁ b₂ : Block} {ofs : Ptrofs} {delta : Int}
    (hm : f b₁ = some (b₂, delta))
    (hp : Mem.weakValidPointer m₁ b₁ (Ptrofs.unsigned ofs) = true) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta)) =
      Ptrofs.unsigned ofs + delta := by
  simp only [Mem.weakValidPointer, Bool.or_eq_true] at hp
  rcases hp with hp | hp
  · exact Mem.address_inject hi ofs hm (.inl (hwf.cur_perm_implies_max hp))
  · exact Mem.address_inject hi ofs hm (.inr (hwf.cur_perm_implies_max hp))

theorem Ptrofs.cmpu_shifted_of_unsigned (c : Comparison)
    (x y x' y' : Ptrofs) (d : Int)
    (hx : Ptrofs.unsigned x' = Ptrofs.unsigned x + d)
    (hy : Ptrofs.unsigned y' = Ptrofs.unsigned y + d) :
    Ptrofs.cmpu c x' y' = Ptrofs.cmpu c x y := by
  have heq : x' = y' ↔ x = y := by
    constructor <;> intro h
    · have hu := congrArg Ptrofs.unsigned h
      apply BitVec.toNat_inj.mp
      apply Int.ofNat_inj.mp
      simpa only [Ptrofs.unsigned, Wrd.unsigned] using
        (show Ptrofs.unsigned x = Ptrofs.unsigned y by omega)
    · have hu := congrArg Ptrofs.unsigned h
      apply BitVec.toNat_inj.mp
      apply Int.ofNat_inj.mp
      simpa only [Ptrofs.unsigned, Wrd.unsigned] using
        (show Ptrofs.unsigned x' = Ptrofs.unsigned y' by omega)
  cases c
  · apply Bool.eq_iff_iff.mpr
    simpa only [Ptrofs.cmpu, Wrd.cmpu, Wrd.eq, beq_iff_eq] using heq
  · apply congrArg (!·)
    apply Bool.eq_iff_iff.mpr
    simpa only [Wrd.eq, beq_iff_eq] using heq
  · change decide (Ptrofs.unsigned x' < Ptrofs.unsigned y') =
      decide (Ptrofs.unsigned x < Ptrofs.unsigned y)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · simp only [Ptrofs.cmpu, Wrd.cmpu]
    apply congrArg (!·)
    change decide (Ptrofs.unsigned y' < Ptrofs.unsigned x') =
      decide (Ptrofs.unsigned y < Ptrofs.unsigned x)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · change decide (Ptrofs.unsigned y' < Ptrofs.unsigned x') =
      decide (Ptrofs.unsigned y < Ptrofs.unsigned x)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · simp only [Ptrofs.cmpu, Wrd.cmpu]
    apply congrArg (!·)
    change decide (Ptrofs.unsigned x' < Ptrofs.unsigned y') =
      decide (Ptrofs.unsigned x < Ptrofs.unsigned y)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

private theorem cmpluPtrPtr_inject
    {f : MemInj} {m₁ m₂ : Mem} (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂)
    {c : Comparison} {b : Bool}
    {b₁ b₁' b₂ b₂' : Block} {ofs₁ ofs₁' ofs₂ ofs₂' : Ptrofs}
    {d₁ d₂ : Int}
    (hm₁ : f b₁ = some (b₁', d₁))
    (ho₁ : ofs₁' = Ptrofs.add ofs₁ (Ptrofs.repr d₁))
    (hm₂ : f b₂ = some (b₂', d₂))
    (ho₂ : ofs₂' = Ptrofs.add ofs₂ (Ptrofs.repr d₂))
    (hsem : Val.cmpluBool (Mem.validPointer m₁) c (.Vptr b₁ ofs₁) (.Vptr b₂ ofs₂) =
      some b) :
    Val.cmpluBool (Mem.validPointer m₂) c (.Vptr b₁' ofs₁') (.Vptr b₂' ofs₂') =
      some b := by
  subst ofs₁'
  subst ofs₂'
  by_cases hs : b₁ = b₂
  · subst b₂
    rw [hm₁] at hm₂
    simp only [Option.some.injEq, Prod.mk.injEq] at hm₂
    rcases hm₂ with ⟨rfl, rfl⟩
    simp [Val.cmpluBool, Archi.ptr64] at hsem ⊢
    rcases hsem with ⟨⟨hw₁, hw₂⟩, rfl⟩
    have sw₁ : Mem.weakValidPointer m₁ b₁ (Ptrofs.unsigned ofs₁) = true := by
      simpa only [Mem.weakValidPointer, Bool.or_eq_true] using hw₁
    have sw₂ : Mem.weakValidPointer m₁ b₁ (Ptrofs.unsigned ofs₂) = true := by
      simpa only [Mem.weakValidPointer, Bool.or_eq_true] using hw₂
    have tw₁ := Mem.weakValidPointer_inject hwf hi hm₁ rfl
      sw₁
    have tw₂ := Mem.weakValidPointer_inject hwf hi hm₁ rfl
      sw₂
    simp only [Mem.weakValidPointer, Bool.or_eq_true] at tw₁ tw₂
    have ha₁ := weakAddress_inject hwf hi hm₁ sw₁
    have ha₂ := weakAddress_inject hwf hi hm₁ sw₂
    exact ⟨⟨tw₁, tw₂⟩, Ptrofs.cmpu_shifted_of_unsigned c _ _ _ _ _ ha₁ ha₂⟩
  · simp [Val.cmpluBool, Archi.ptr64, hs] at hsem
    rcases hsem with ⟨⟨hp₁, hp₂⟩, hc⟩
    have tp₁ := Mem.validPointer_inject hwf hi hm₁ rfl hp₁
    have tp₂ := Mem.validPointer_inject hwf hi hm₂ rfl hp₂
    by_cases ht : b₁' = b₂'
    · subst b₂'
      have hn := hi.noOverlap b₁ b₁' d₁ b₂ b₁' d₂
        (Ptrofs.unsigned ofs₁) (Ptrofs.unsigned ofs₂) hs hm₁ hm₂
        (hwf.cur_perm_implies_max hp₁) (hwf.cur_perm_implies_max hp₂)
      rcases hn with hn | hn
      · exact (hn rfl).elim
      · have ha₁ := Mem.address_inject hi ofs₁ hm₁
          (.inl (hwf.cur_perm_implies_max hp₁))
        have ha₂ := Mem.address_inject hi ofs₂ hm₂
          (.inl (hwf.cur_perm_implies_max hp₂))
        have hof : Ptrofs.add ofs₁ (Ptrofs.repr d₁) ≠
            Ptrofs.add ofs₂ (Ptrofs.repr d₂) := by
          intro he
          have hu := congrArg Ptrofs.unsigned he
          rw [ha₁, ha₂] at hu
          exact hn hu
        cases c <;> simp_all [Val.cmpluBool, Archi.ptr64, Val.cmpDifferentBlocks,
          Ptrofs.cmpu, Wrd.cmpu, Wrd.eq]
    · simp [Val.cmpluBool, Archi.ptr64, ht, tp₁, tp₂, hc]

private theorem cmpluLongPtr_inject
    {f : MemInj} {m₁ m₂ : Mem} (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂)
    {c : Comparison} {b : Bool} {n : I64}
    {b₁ b₂ : Block} {ofs₁ ofs₂ : Ptrofs} {d : Int}
    (hm : f b₁ = some (b₂, d))
    (ho : ofs₂ = Ptrofs.add ofs₁ (Ptrofs.repr d))
    (hsem : Val.cmpluBool (Mem.validPointer m₁) c (.Vlong n) (.Vptr b₁ ofs₁) = some b) :
    Val.cmpluBool (Mem.validPointer m₂) c (.Vlong n) (.Vptr b₂ ofs₂) = some b := by
  subst ofs₂
  simp [Val.cmpluBool, Archi.ptr64] at hsem ⊢
  rcases hsem with ⟨⟨hz, hw⟩, hc⟩
  have sw : Mem.weakValidPointer m₁ b₁ (Ptrofs.unsigned ofs₁) = true := by
    simpa only [Mem.weakValidPointer, Bool.or_eq_true] using hw
  have tw := Mem.weakValidPointer_inject hwf hi hm rfl sw
  simp only [Mem.weakValidPointer, Bool.or_eq_true] at tw
  exact ⟨⟨hz, tw⟩, hc⟩

private theorem cmpluPtrLong_inject
    {f : MemInj} {m₁ m₂ : Mem} (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂)
    {c : Comparison} {b : Bool} {n : I64}
    {b₁ b₂ : Block} {ofs₁ ofs₂ : Ptrofs} {d : Int}
    (hm : f b₁ = some (b₂, d))
    (ho : ofs₂ = Ptrofs.add ofs₁ (Ptrofs.repr d))
    (hsem : Val.cmpluBool (Mem.validPointer m₁) c (.Vptr b₁ ofs₁) (.Vlong n) = some b) :
    Val.cmpluBool (Mem.validPointer m₂) c (.Vptr b₂ ofs₂) (.Vlong n) = some b := by
  subst ofs₂
  simp [Val.cmpluBool, Archi.ptr64] at hsem ⊢
  rcases hsem with ⟨⟨hz, hw⟩, hc⟩
  have sw : Mem.weakValidPointer m₁ b₁ (Ptrofs.unsigned ofs₁) = true := by
    simpa only [Mem.weakValidPointer, Bool.or_eq_true] using hw
  have tw := Mem.weakValidPointer_inject hwf hi hm rfl sw
  simp only [Mem.weakValidPointer, Bool.or_eq_true] at tw
  exact ⟨⟨hz, tw⟩, hc⟩

theorem cmpluBool_inject
    {f : MemInj} {m₁ m₂ : Mem} (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂)
    {c : Comparison} {v₁ tv₁ v₂ tv₂ : Val} {b : Bool}
    (hsem : Val.cmpluBool (Mem.validPointer m₁) c v₁ v₂ = some b)
    (hv₁ : Val.Inject f v₁ tv₁) (hv₂ : Val.Inject f v₂ tv₂) :
    Val.cmpluBool (Mem.validPointer m₂) c tv₁ tv₂ = some b := by
  cases hv₁ with
  | long n =>
      cases hv₂ with
      | ptr b₁ ofs₁ b₂ ofs₂ d hm ho =>
          exact cmpluLongPtr_inject hwf hi hm ho hsem
      | long => simpa [Val.cmpluBool, Archi.ptr64] using hsem
      | undef => simp [Val.cmpluBool, Archi.ptr64] at hsem
      | int => simp [Val.cmpluBool, Archi.ptr64] at hsem
      | float => simp [Val.cmpluBool, Archi.ptr64] at hsem
      | single => simp [Val.cmpluBool, Archi.ptr64] at hsem
  | ptr b₁ ofs₁ b₁' ofs₁' d₁ hm₁ ho₁ =>
      cases hv₂ with
      | long n => exact cmpluPtrLong_inject hwf hi hm₁ ho₁ hsem
      | ptr b₂ ofs₂ b₂' ofs₂' d₂ hm₂ ho₂ =>
          exact cmpluPtrPtr_inject hwf hi hm₁ ho₁ hm₂ ho₂ hsem
      | undef => simp [Val.cmpluBool, Archi.ptr64] at hsem
      | int => simp [Val.cmpluBool, Archi.ptr64] at hsem
      | float => simp [Val.cmpluBool, Archi.ptr64] at hsem
      | single => simp [Val.cmpluBool, Archi.ptr64] at hsem
  | int => cases hv₂ <;> simp_all [Val.cmpluBool, Archi.ptr64]
  | float => cases hv₂ <;> simp_all [Val.cmpluBool, Archi.ptr64]
  | single => cases hv₂ <;> simp_all [Val.cmpluBool, Archi.ptr64]
  | undef => cases hv₂ <;> simp_all [Val.cmpluBool, Archi.ptr64]

theorem cmpPtrInject_of_inject {f : MemInj} {m₁ m₂ : Mem}
    (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂) :
    CmpPtrInject f m₁ m₂ := by
  intro c v₁ tv₁ v₂ tv₂ r hsem hv₁ hv₂
  simp only [cmpPtr, Archi.ptr64, if_true] at hsem ⊢
  cases hb : Val.cmpluBool (Mem.validPointer m₁) c v₁ v₂ with
  | none => simp [hb] at hsem
  | some b =>
      have hb' := cmpluBool_inject hwf hi hb hv₁ hv₂
      rw [hb']
      simpa [hb] using hsem

private theorem cmpPtr_result_self {f : MemInj} {m : Mem} {c : Comparison}
    {v₁ v₂ r : Val} (hsem : cmpPtr m c v₁ v₂ = some r) :
    Val.Inject f r r := by
  simp only [cmpPtr, Archi.ptr64, if_true] at hsem
  cases hb : Val.cmpluBool (Mem.validPointer m) c v₁ v₂ with
  | none => simp [hb] at hsem
  | some b =>
      simp only [hb, Option.map_some, Option.some.injEq] at hsem
      rw [← hsem]
      cases b <;> exact .int _

private theorem vptrofs_inject_self (f : MemInj) (ofs : Ptrofs) :
    Val.Inject f (Val.Vptrofs ofs) (Val.Vptrofs ofs) := by
  simp only [Val.Vptrofs, Archi.ptr64, if_true]
  exact .long _

private theorem ofBool_inject_self (f : MemInj) (b : Bool) :
    Val.Inject f (Val.ofBool b) (Val.ofBool b) := by
  cases b <;> exact .int _

private theorem semCmp_inject
    {f : MemInj} {m₁ m₂ : Mem} (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂)
    {c : Comparison} {v₁ tv₁ v₂ tv₂ r : Val} {ty₁ ty₂ : CType}
    (hsem : semCmp c v₁ ty₁ v₂ ty₂ m₁ = some r)
    (hv₁ : Val.Inject f v₁ tv₁) (hv₂ : Val.Inject f v₂ tv₂) :
    ∃ tr, semCmp c tv₁ ty₁ tv₂ ty₂ m₂ = some tr ∧ Val.Inject f r tr := by
  unfold semCmp at hsem ⊢
  cases hc : classifyCmp ty₁ ty₂ <;> simp only [hc] at hsem ⊢
  · exact ⟨r, cmpPtrInject_of_inject hwf hi _ _ _ _ _ _ hsem hv₁ hv₂,
      cmpPtr_result_self hsem⟩
  · cases hv₂ with
    | int n =>
        exact ⟨r, cmpPtrInject_of_inject hwf hi _ _ _ _ _ _ hsem hv₁
          (vptrofs_inject_self f (ptrofsOfInt _ n)), cmpPtr_result_self hsem⟩
    | ptr => simp [Archi.ptr64] at hsem
    | undef => simp at hsem
    | long => simp at hsem
    | float => simp at hsem
    | single => simp at hsem
  · cases hv₁ with
    | int n =>
        exact ⟨r, cmpPtrInject_of_inject hwf hi _ _ _ _ _ _ hsem
          (vptrofs_inject_self f (ptrofsOfInt _ n)) hv₂, cmpPtr_result_self hsem⟩
    | ptr => simp [Archi.ptr64] at hsem
    | undef => simp at hsem
    | long => simp at hsem
    | float => simp at hsem
    | single => simp at hsem
  · cases hv₂ with
    | long n =>
        exact ⟨r, cmpPtrInject_of_inject hwf hi _ _ _ _ _ _ hsem hv₁
          (vptrofs_inject_self f (Ptrofs.ofInt64 n)), cmpPtr_result_self hsem⟩
    | ptr _ _ _ _ _ hm ho =>
        exact ⟨r, cmpPtrInject_of_inject hwf hi _ _ _ _ _ _ hsem hv₁
          (.ptr _ _ _ _ _ hm ho), cmpPtr_result_self hsem⟩
    | undef => simp at hsem
    | int => simp at hsem
    | float => simp at hsem
    | single => simp at hsem
  · cases hv₁ with
    | long n =>
        exact ⟨r, cmpPtrInject_of_inject hwf hi _ _ _ _ _ _ hsem
          (vptrofs_inject_self f (Ptrofs.ofInt64 n)) hv₂, cmpPtr_result_self hsem⟩
    | ptr _ _ _ _ _ hm ho =>
        exact ⟨r, cmpPtrInject_of_inject hwf hi _ _ _ _ _ _ hsem
          (.ptr _ _ _ _ _ hm ho) hv₂, cmpPtr_result_self hsem⟩
    | undef => simp at hsem
    | int => simp at hsem
    | float => simp at hsem
    | single => simp at hsem
  · exact semBinarith_inject_local hwf hi _ _ _ _
      (by intro sg x y r hr; simp only [Option.some.injEq] at hr
          rw [← hr]; exact ofBool_inject_self f _)
      (by intro sg x y r hr; simp only [Option.some.injEq] at hr
          rw [← hr]; exact ofBool_inject_self f _)
      (by intro x y r hr; simp only [Option.some.injEq] at hr
          rw [← hr]; exact ofBool_inject_self f _)
      (by intro x y r hr; simp only [Option.some.injEq] at hr
          rw [← hr]; exact ofBool_inject_self f _) hsem hv₁ hv₂

theorem pointerBinaryInject_of_inject {f : MemInj} {m₁ m₂ : Mem}
    (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂) :
    PointerBinaryInject f m₁ m₂ where
  add := by
    intro cenv v₁ tv₁ ty₁ v₂ tv₂ ty₂ r hsem hv₁ hv₂
    exact semAdd_inject hwf hi hsem hv₁ hv₂
  sub := by
    intro cenv v₁ tv₁ ty₁ v₂ tv₂ ty₂ r hsem hv₁ hv₂
    exact semSub_inject hwf hi hsem hv₁ hv₂
  cmp := by
    intro c v₁ tv₁ ty₁ v₂ tv₂ ty₂ r hsem hv₁ hv₂
    exact semCmp_inject hwf hi hsem hv₁ hv₂

/-- Closed form of `semBinaryOperation_inject`, with the pointer obligations
    discharged from memory well-formedness and injection. -/
theorem semBinaryOperation_inject_full
    {f : MemInj} {m₁ m₂ : Mem} (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂)
    {cenv : CompositeEnv} {op : BinaryOperation}
    {v₁ tv₁ v₂ tv₂ r : Val} {ty₁ ty₂ : CType}
    (hsem : semBinaryOperation cenv op v₁ ty₁ v₂ ty₂ m₁ = some r)
    (hv₁ : Val.Inject f v₁ tv₁) (hv₂ : Val.Inject f v₂ tv₂) :
    ∃ tr, semBinaryOperation cenv op tv₁ ty₁ tv₂ ty₂ m₂ = some tr ∧
      Val.Inject f r tr :=
  semBinaryOperation_inject hwf hi (pointerBinaryInject_of_inject hwf hi) hsem hv₁ hv₂


end CompCert
