/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Cop.v` of CompCert 3.17.

Original notice of CompCert 3.17 `cfrontend/Cop.v`, verbatim:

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
from 2026-09-26 to 2026-11-11 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.CopProof
import CompCert.Common.ValuesProof
import CompCert.Common.MemoryProof
import CompCert.Common.MemoryWf

/-!
# Injection properties of C operators

This file is the Lean counterpart of the injection section of CompCert's
`Cop.v`.  Memory well-formedness is explicit because Lean's executable memory
record erases the proof fields carried by Coq's `Mem.mem`.
-/

namespace CompCert

namespace Mem

theorem validPointer_inject {f : MemInj} {m₁ m₂ : Mem}
    (hwf : Wf m₁) (hi : Inject f m₁ m₂)
    {b₁ b₂ : Block} {ofs₁ ofs₂ : Ptrofs} {delta : Int}
    (hm : f b₁ = some (b₂, delta))
    (ho : ofs₂ = Ptrofs.add ofs₁ (Ptrofs.repr delta))
    (hp : validPointer m₁ b₁ (Ptrofs.unsigned ofs₁) = true) :
    validPointer m₂ b₂ (Ptrofs.unsigned ofs₂) = true := by
  have hmax := hwf.cur_perm_implies_max hp
  have hadd := address_inject hi ofs₁ hm (.inl hmax)
  rw [ho, hadd]
  exact perm_inject hi hm hp

theorem weakValidPointer_inject {f : MemInj} {m₁ m₂ : Mem}
    (hwf : Wf m₁) (hi : Inject f m₁ m₂)
    {b₁ b₂ : Block} {ofs₁ ofs₂ : Ptrofs} {delta : Int}
    (hm : f b₁ = some (b₂, delta))
    (ho : ofs₂ = Ptrofs.add ofs₁ (Ptrofs.repr delta))
    (hp : weakValidPointer m₁ b₁ (Ptrofs.unsigned ofs₁) = true) :
    weakValidPointer m₂ b₂ (Ptrofs.unsigned ofs₂) = true := by
  simp only [weakValidPointer, Bool.or_eq_true] at hp ⊢
  rcases hp with hp | hp
  · exact .inl (validPointer_inject hwf hi hm ho hp)
  · right
    have hmax := hwf.cur_perm_implies_max hp
    have hadd := address_inject hi ofs₁ hm (.inr hmax)
    rw [ho, hadd]
    have ht := perm_inject hi hm hp
    change Mem.perm m₂ b₂ (Ptrofs.unsigned ofs₁ + delta - 1) .Cur .Nonempty = true
    rw [show Ptrofs.unsigned ofs₁ + delta - 1 =
      (Ptrofs.unsigned ofs₁ - 1) + delta by omega]
    exact ht

theorem weakValidPointer_inject_val {f : MemInj} {m₁ m₂ : Mem}
    (hwf : Wf m₁) (hi : Inject f m₁ m₂)
    {b : Block} {ofs : Ptrofs} {tv : Val}
    (hv : Val.Inject f (.Vptr b ofs) tv)
    (hp : weakValidPointer m₁ b (Ptrofs.unsigned ofs) = true) :
    ∃ b' ofs', tv = .Vptr b' ofs' ∧
      weakValidPointer m₂ b' (Ptrofs.unsigned ofs') = true := by
  cases hv with
  | ptr b ofs b' ofs' delta hm ho =>
      exact ⟨b', ofs', rfl, weakValidPointer_inject hwf hi hm ho hp⟩

end Mem

theorem semSwitchArg_inject {f : MemInj} {v tv : Val} {ty : CType} {n : Int}
    (hsem : semSwitchArg v ty = some n) (hv : Val.Inject f v tv) :
    semSwitchArg tv ty = some n := by
  cases ty <;> cases v <;> cases hv <;> simp_all [semSwitchArg]

theorem boolVal_inject {f : MemInj} {m₁ m₂ : Mem} (hwf : Mem.Wf m₁)
    (hi : Mem.Inject f m₁ m₂) {v tv : Val} {ty : CType} {b : Bool}
    (hsem : boolVal v ty m₁ = some b) (hv : Val.Inject f v tv) :
    boolVal tv ty m₂ = some b := by
  cases hc : classifyBool ty <;> cases hv <;> simp_all [boolVal]
  all_goals
    have hp := hsem.2.1
    exact Mem.weakValidPointer_inject hwf hi ‹f _ = some _› rfl hp

theorem semCast_inject {f : MemInj} {m₁ m₂ : Mem} (hwf : Mem.Wf m₁)
    (hi : Mem.Inject f m₁ m₂) {v tv : Val} {ty₁ ty : CType} {r : Val}
    (hsem : semCast v ty₁ ty m₁ = some r) (hv : Val.Inject f v tv) :
    ∃ tr, semCast tv ty₁ ty m₂ = some tr ∧ Val.Inject f r tr := by
  cases hv with
  | int i =>
      cases hc : classifyCast ty₁ ty <;> simp_all [semCast, Val.Vone]
      all_goals grind [Val.inject_of_eq_nonptr]
  | long i =>
      cases hc : classifyCast ty₁ ty <;> simp_all [semCast, Val.Vone]
      all_goals grind [Val.inject_of_eq_nonptr]
  | float x =>
      cases hc : classifyCast ty₁ ty <;> simp_all [semCast, Val.Vone]
      all_goals grind [Val.inject_of_eq_nonptr]
  | single x =>
      cases hc : classifyCast ty₁ ty <;> simp_all [semCast, Val.Vone]
      all_goals grind [Val.inject_of_eq_nonptr]
  | undef tv =>
      cases hc : classifyCast ty₁ ty <;> simp_all [semCast]
      rw [← hsem]
      exact .undef tv
  | ptr b₁ ofs₁ b₂ ofs₂ delta mapped offset =>
      cases hc : classifyCast ty₁ ty <;> simp_all [semCast, Val.Vone]
      all_goals
        first
        | (rcases hsem with ⟨_, hp, rfl⟩
           have hp' := Mem.weakValidPointer_inject hwf hi mapped offset hp
           rw [offset] at hp'
           exact ⟨_, ⟨hp', rfl⟩, .int _⟩)
        | (rw [← hsem.2]
           exact .ptr b₁ ofs₁ b₂
             (Ptrofs.add ofs₁ (Ptrofs.repr delta)) delta mapped rfl)
        | (subst r
           exact .ptr b₁ ofs₁ b₂
             (Ptrofs.add ofs₁ (Ptrofs.repr delta)) delta mapped rfl)

theorem semUnaryOperation_inject {f : MemInj} {m₁ m₂ : Mem}
    (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂)
    {op : UnaryOperation} {v tv : Val} {ty : CType} {r : Val}
    (hsem : semUnaryOperation op v ty m₁ = some r)
    (hv : Val.Inject f v tv) :
    ∃ tr, semUnaryOperation op tv ty m₂ = some tr ∧ Val.Inject f r tr := by
  cases op with
  | Onotbool =>
      simp only [semUnaryOperation, semNotbool] at hsem ⊢
      cases hb : boolVal v ty m₁ with
      | none => simp [hb] at hsem
      | some b =>
          simp only [hb, Option.map_some, Option.some.injEq] at hsem
          subst r
          have hb' := boolVal_inject hwf hi hb hv
          rw [hb']
          refine ⟨Val.ofBool (!b), rfl, ?_⟩
          cases b <;> exact .int _
  | Onotint =>
      cases hc : classifyNotint ty <;> cases hv <;>
        simp_all [semUnaryOperation, semNotint]
      all_goals grind [Val.inject_of_eq_nonptr]
  | Oneg =>
      cases hc : classifyNeg ty <;> cases hv <;>
        simp_all [semUnaryOperation, semNeg]
      all_goals grind [Val.inject_of_eq_nonptr]
  | Oabsfloat =>
      cases hc : classifyNeg ty <;> cases hv <;>
        simp_all [semUnaryOperation, semAbsfloat]
      all_goals grind [Val.inject_of_eq_nonptr]

private theorem semBinarith_inject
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

/-- The one comparison fact still missing from `ValuesProof`: CompCert-Coq
    packages it as `Val.cmpu_bool_inject` / `Val.cmplu_bool_inject`.  Keeping it
    as a named premise makes the remaining port independent of the future
    pointer-comparison library. -/
def CmpPtrInject (f : MemInj) (m₁ m₂ : Mem) : Prop :=
  ∀ c v₁ tv₁ v₂ tv₂ r,
    cmpPtr m₁ c v₁ v₂ = some r →
    Val.Inject f v₁ tv₁ → Val.Inject f v₂ tv₂ →
    cmpPtr m₂ c tv₁ tv₂ = some r

/-- Explicit boundary of the current port.  These are exactly the three
    CompCert-Coq helper lemmas whose Lean prerequisites are not available yet:
    pointer addition, pointer subtraction, and pointer comparison injection.
    All purely scalar binary operators are discharged below. -/
structure PointerBinaryInject (f : MemInj) (m₁ m₂ : Mem) : Prop where
  add : ∀ cenv v₁ tv₁ ty₁ v₂ tv₂ ty₂ r,
    semAdd cenv v₁ ty₁ v₂ ty₂ m₁ = some r →
    Val.Inject f v₁ tv₁ → Val.Inject f v₂ tv₂ →
    ∃ tr, semAdd cenv tv₁ ty₁ tv₂ ty₂ m₂ = some tr ∧ Val.Inject f r tr
  sub : ∀ cenv v₁ tv₁ ty₁ v₂ tv₂ ty₂ r,
    semSub cenv v₁ ty₁ v₂ ty₂ m₁ = some r →
    Val.Inject f v₁ tv₁ → Val.Inject f v₂ tv₂ →
    ∃ tr, semSub cenv tv₁ ty₁ tv₂ ty₂ m₂ = some tr ∧ Val.Inject f r tr
  cmp : ∀ c v₁ tv₁ ty₁ v₂ tv₂ ty₂ r,
    semCmp c v₁ ty₁ v₂ ty₂ m₁ = some r →
    Val.Inject f v₁ tv₁ → Val.Inject f v₂ tv₂ →
    ∃ tr, semCmp c tv₁ ty₁ tv₂ ty₂ m₂ = some tr ∧ Val.Inject f r tr

private theorem semShift_inject
    {f : MemInj}
    (semInt : Signedness → I32 → I32 → I32)
    (semLong : Signedness → I64 → I64 → I64)
    {v₁ tv₁ v₂ tv₂ : Val} {ty₁ ty₂ : CType} {r : Val}
    (hsem : semShift semInt semLong v₁ ty₁ v₂ ty₂ = some r)
    (hv₁ : Val.Inject f v₁ tv₁) (hv₂ : Val.Inject f v₂ tv₂) :
    semShift semInt semLong tv₁ ty₁ tv₂ ty₂ = some r ∧ Val.Inject f r r := by
  cases hc : classifyShift ty₁ ty₂ <;> cases hv₁ <;> cases hv₂ <;>
    simp_all [semShift]
  all_goals rcases hsem with ⟨_, hval⟩
  all_goals rw [← hval]
  all_goals first | exact .int _ | exact .long _

theorem semBinaryOperation_inject
    {f : MemInj} {m₁ m₂ : Mem} (hwf : Mem.Wf m₁) (hi : Mem.Inject f m₁ m₂)
    (hptr : PointerBinaryInject f m₁ m₂)
    {cenv : CompositeEnv} {op : BinaryOperation}
    {v₁ tv₁ v₂ tv₂ r : Val} {ty₁ ty₂ : CType}
    (hsem : semBinaryOperation cenv op v₁ ty₁ v₂ ty₂ m₁ = some r)
    (hv₁ : Val.Inject f v₁ tv₁) (hv₂ : Val.Inject f v₂ tv₂) :
    ∃ tr, semBinaryOperation cenv op tv₁ ty₁ tv₂ ty₂ m₂ = some tr ∧
      Val.Inject f r tr := by
  cases op <;> simp only [semBinaryOperation] at hsem ⊢
  · exact hptr.add _ _ _ _ _ _ _ _ hsem hv₁ hv₂
  · exact hptr.sub _ _ _ _ _ _ _ _ hsem hv₁ hv₂
  · apply semBinarith_inject hwf hi <;> try assumption
    all_goals intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr]
  · apply semBinarith_inject hwf hi <;> try assumption
    all_goals intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr]
  · apply semBinarith_inject hwf hi <;> try assumption
    all_goals intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr]
  · apply semBinarith_inject hwf hi <;> try assumption
    all_goals intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr]
  · apply semBinarith_inject hwf hi <;> try assumption
    all_goals intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr]
  · apply semBinarith_inject hwf hi <;> try assumption
    all_goals intros <;> simp_all <;> grind [Val.inject_of_eq_nonptr]
  · exact ⟨r, (semShift_inject _ _ hsem hv₁ hv₂).1,
      (semShift_inject _ _ hsem hv₁ hv₂).2⟩
  · exact ⟨r, (semShift_inject _ _ hsem hv₁ hv₂).1,
      (semShift_inject _ _ hsem hv₁ hv₂).2⟩
  all_goals exact hptr.cmp _ _ _ _ _ _ _ _ hsem hv₁ hv₂

end CompCert
