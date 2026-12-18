/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Values.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Values.v`, verbatim:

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
from 2026-09-26 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.Values

/-!
# Relational theory of values

This file starts the proof-oriented part of CompCert's `common/Values.v`.
The executable definitions stay in `Values.lean`; memory injections and the
relations they induce live here so that clients which only execute programs do
not pay for the compiler-correctness layer.
-/

namespace CompCert

/-- CompCert's `meminj`: a source block is either unmapped, or mapped to a
target block at a byte displacement. -/
abbrev MemInj := Block → Option (Block × Int)

namespace MemInj

/-- A source block has a target in the injection. -/
def Mapped (f : MemInj) (b : Block) : Prop :=
  ∃ b' delta, f b = some (b', delta)

/-- A source block has no target in the injection. -/
def Unmapped (f : MemInj) (b : Block) : Prop :=
  f b = none

/-- Pointwise growth of an injection.  Existing mappings cannot change. -/
def Incr (f f' : MemInj) : Prop :=
  ∀ b b' delta, f b = some (b', delta) → f' b = some (b', delta)

/-- The identity injection. -/
def id : MemInj := fun b => some (b, 0)

/-- Composition adds the two byte displacements. -/
def comp (f g : MemInj) : MemInj := fun b =>
  match f b with
  | none => none
  | some (b', delta) =>
      match g b' with
      | none => none
      | some (b'', delta') => some (b'', delta + delta')

theorem incr_refl (f : MemInj) : Incr f f := by
  intro b b' delta h
  exact h

theorem incr_trans {f g h : MemInj} (hfg : Incr f g) (hgh : Incr g h) : Incr f h := by
  intro b b' delta hb
  exact hgh b b' delta (hfg b b' delta hb)

theorem mapped_of_incr {f g : MemInj} (hfg : Incr f g) {b : Block} :
    Mapped f b → Mapped g b := by
  rintro ⟨b', delta, hb⟩
  exact ⟨b', delta, hfg b b' delta hb⟩

theorem not_mapped_iff_unmapped {f : MemInj} {b : Block} :
    ¬ Mapped f b ↔ Unmapped f b := by
  unfold Mapped Unmapped
  cases h : f b with
  | none => simp
  | some p =>
      rcases p with ⟨b', delta⟩
      simp

end MemInj

namespace Val

@[simp] theorem eq_self (v : Val) : Val.eq v v = true := by
  cases v <;> simp [Val.eq, CFloat.eqDec, CFloat32.eqDec]

theorem eq_eq_true {v v' : Val} (h : Val.eq v v' = true) : v = v' := by
  cases v <;> cases v' <;>
    simp [Val.eq, CFloat.eqDec, CFloat32.eqDec] at h <;>
    simp_all
  case Vfloat.Vfloat f₁ f₂ => cases f₁; cases f₂; simp_all
  case Vsingle.Vsingle f₁ f₂ => cases f₁; cases f₂; simp_all

/-- `Val.inject`: scalar values are preserved, pointers are translated by the
memory injection, and an undefined value can refine to any value. -/
inductive Inject (f : MemInj) : Val → Val → Prop where
  | int (i : I32) : Inject f (.Vint i) (.Vint i)
  | long (i : I64) : Inject f (.Vlong i) (.Vlong i)
  | float (x : CFloat) : Inject f (.Vfloat x) (.Vfloat x)
  | single (x : CFloat32) : Inject f (.Vsingle x) (.Vsingle x)
  | ptr (b₁ : Block) (ofs₁ : Ptrofs) (b₂ : Block) (ofs₂ : Ptrofs) (delta : Int)
      (mapped : f b₁ = some (b₂, delta))
      (offset : ofs₂ = Ptrofs.add ofs₁ (Ptrofs.repr delta)) :
      Inject f (.Vptr b₁ ofs₁) (.Vptr b₂ ofs₂)
  | undef (v : Val) : Inject f .Vundef v

/-- Pointwise lifting of `Inject` to lists. -/
inductive InjectList (f : MemInj) : List Val → List Val → Prop where
  | nil : InjectList f [] []
  | cons {v v' : Val} {vl vl' : List Val} :
      Inject f v v' → InjectList f vl vl' → InjectList f (v :: vl) (v' :: vl')

theorem inject_undef (f : MemInj) (v : Val) : Inject f .Vundef v := .undef v

theorem inject_of_eq_nonptr (f : MemInj) {v : Val}
    (h : ∀ b ofs, v ≠ .Vptr b ofs) : Inject f v v := by
  cases v with
  | Vundef => exact .undef .Vundef
  | Vint i => exact .int i
  | Vlong i => exact .long i
  | Vfloat x => exact .float x
  | Vsingle x => exact .single x
  | Vptr b ofs => exact absurd rfl (h b ofs)

theorem inject_incr {f g : MemInj} {v v' : Val}
    (hfg : MemInj.Incr f g) (h : Inject f v v') : Inject g v v' := by
  cases h with
  | int i => exact .int i
  | long i => exact .long i
  | float x => exact .float x
  | single x => exact .single x
  | ptr b₁ ofs₁ b₂ ofs₂ delta hm ho =>
      exact .ptr b₁ ofs₁ b₂ ofs₂ delta (hfg b₁ b₂ delta hm) ho
  | undef _ => exact Inject.undef _

theorem injectList_incr {f g : MemInj} {vl vl' : List Val}
    (hfg : MemInj.Incr f g) (h : InjectList f vl vl') : InjectList g vl vl' := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (inject_incr hfg hv) ih

theorem injectList_length {f : MemInj} {vl vl' : List Val}
    (h : InjectList f vl vl') : vl.length = vl'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- An injection is functional on the right for a defined source value. -/
theorem inject_right_unique {f : MemInj} {v v₁ v₂ : Val}
    (h₁ : Inject f v v₁) (h₂ : Inject f v v₂) (hd : v ≠ .Vundef) : v₁ = v₂ := by
  cases h₁ <;> cases h₂ <;> try contradiction <;> try rfl
  case ptr.ptr b ofs b₁ ofs₁ delta₁ hm₁ ho₁ b₂ ofs₂ delta₂ hm₂ ho₂ =>
    rw [hm₁] at hm₂
    cases hm₂
    rw [ho₁, ho₂]
  all_goals rfl

theorem inject_id_refl (v : Val) : Inject MemInj.id v v := by
  cases v with
  | Vundef => exact .undef .Vundef
  | Vint i => exact .int i
  | Vlong i => exact .long i
  | Vfloat x => exact .float x
  | Vsingle x => exact .single x
  | Vptr b ofs =>
      apply Inject.ptr b ofs b ofs 0 rfl
      simp [Ptrofs.add, Ptrofs.repr, Wrd.add, Wrd.repr]

theorem injectList_id_refl (vl : List Val) : InjectList MemInj.id vl vl := by
  induction vl with
  | nil => exact .nil
  | cons v vl ih => exact .cons (inject_id_refl v) ih

theorem offsetPtr_inject {f : MemInj} {v v' : Val} (delta : Ptrofs)
    (h : Inject f v v') : Inject f (offsetPtr v delta) (offsetPtr v' delta) := by
  cases h with
  | int i => exact .undef .Vundef
  | long i => exact .undef .Vundef
  | float x => exact .undef .Vundef
  | single x => exact .undef .Vundef
  | undef _ => exact Inject.undef _
  | ptr b₁ ofs₁ b₂ ofs₂ d hm ho =>
      apply Inject.ptr b₁ (Ptrofs.add ofs₁ delta) b₂ (Ptrofs.add ofs₂ delta) d hm
      rw [ho]
      simp only [Ptrofs.add, Wrd.add]
      calc
        ofs₁ + Ptrofs.repr d + delta = ofs₁ + (Ptrofs.repr d + delta) :=
          BitVec.add_assoc _ _ _
        _ = ofs₁ + (delta + Ptrofs.repr d) :=
          congrArg (ofs₁ + ·) (BitVec.add_comm _ _)
        _ = ofs₁ + delta + Ptrofs.repr d :=
          (BitVec.add_assoc _ _ _).symm

/-- Loading a value through a chunk preserves value injection. -/
theorem loadResult_inject {f : MemInj} {v v' : Val} (chunk : MemoryChunk)
    (h : Inject f v v') : Inject f (loadResult chunk v) (loadResult chunk v') := by
  cases h with
  | int i =>
      cases chunk <;> simp only [loadResult]
      case Mbool =>
        by_cases hb : isBool (.Vint (Wrd.zeroExt 8 i))
        · simp [normBool, hb]; exact .int _
        · simp [normBool, hb]; exact .undef _
      all_goals constructor
  | long i => cases chunk <;> simp [loadResult] <;> constructor
  | float x => cases chunk <;> simp [loadResult] <;> constructor
  | single x => cases chunk <;> simp [loadResult] <;> constructor
  | undef _ => cases chunk <;> exact Inject.undef _
  | ptr b₁ ofs₁ b₂ ofs₂ delta hm ho =>
      cases chunk <;> simp [loadResult] <;>
        first | exact Inject.undef _ | exact Inject.ptr b₁ ofs₁ b₂ ofs₂ delta hm ho

end Val

end CompCert
