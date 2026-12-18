/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Ctypes.v` of CompCert 3.17.

Original notice of CompCert 3.17 `cfrontend/Ctypes.v`, verbatim:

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
from 2026-09-26 to 2026-10-27 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.Ctypes
import CompCert.Lib.MapsProof

/-!
# Proof-only invariants erased from CompCert composite environments

CompCert's `composite` record (`Ctypes.v`) carries three proof fields:
`co_sizeof_pos : co_sizeof >= 0`, `co_alignof_two_p : exists n, co_alignof =
two_power_nat n` and `co_sizeof_alignof : (co_alignof | co_sizeof)`.  The
port's `Composite` erases them, so the facts the proofs need about the
composites of an environment are collected in `CompositeEnv.Wf`.  Its fields
constrain only the composites *present* in the environment (an absent
composite has size `0` and block-copy alignment `1`, as in CompCert), and each
field is a consequence of the three record fields (`Wf.of_rocqFields`).

* `blockcopyAlign`, `blockcopySize`: what `alignof_blockcopy_1248` and
  `sizeof_alignof_blockcopy_compat` use (`co_alignof_two_p`,
  `co_sizeof_alignof`);
* `sizeofNonneg`: `co_sizeof_pos`, used by `sizeof_pos` (here
  `sizeof_nonneg`), itself used by `make_memcpy_correct` (the memcpy
  semantics asks for a nonnegative size).

An earlier version had, instead of `sizeofNonneg`, a field `byCopySizePos :
∀ ty, accessMode ty = .By_copy → 0 < sizeof env ty`.  It has no CompCert
counterpart and is unsatisfiable (`Tstruct 0 noattr` is by-copy and has size
`0`, identifier `0` being absent from every `PTree`); CompCert treats the
zero-size copy as a separate case (`SimplLocalsproof.assign_loc_inject`).  The
current structure is implied by the old field set (`Wf.of_byCopySizePos`), so
every theorem taking `Wf` became stronger.

`wfCheck` decides `Wf` on the finite `PTree` (`wfCheck_iff`).
-/

namespace CompCert

namespace CompositeEnv

/-- The fragment of CompCert's composite invariants (the proof fields of the
`composite` record) used by the proofs, for the composites present in `env`. -/
structure Wf (env : CompositeEnv) : Prop where
  blockcopyAlign : ∀ id co, env.get id = some co →
    min 8 co.coAlignof = 1 ∨ min 8 co.coAlignof = 2 ∨
      min 8 co.coAlignof = 4 ∨ min 8 co.coAlignof = 8
  blockcopySize : ∀ id co, env.get id = some co →
    zdivides (min 8 co.coAlignof) co.coSizeof = true
  sizeofNonneg : ∀ id co, env.get id = some co → 0 ≤ co.coSizeof

/-- The three proof fields of CompCert's `composite` record, erased by the
port: `co_sizeof_pos`, `co_alignof_two_p`, `co_sizeof_alignof`. -/
structure RocqCompositeFields (co : Composite) : Prop where
  sizeofPos : 0 ≤ co.coSizeof
  alignofTwoP : ∃ n : Nat, co.coAlignof = 2 ^ n
  sizeofAlignof : co.coAlignof ∣ co.coSizeof

private theorem zdivides_of_dvd {a b : Int} (ha : a ≠ 0) (h : a ∣ b) :
    zdivides a b = true := by
  simp only [zdivides, zmod, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨ha, Int.fmod_eq_zero_of_dvd h⟩

private theorem min8_two_pow (n : Nat) :
    (min 8 ((2 : Int) ^ n) = 1 ∨ min 8 ((2 : Int) ^ n) = 2 ∨
      min 8 ((2 : Int) ^ n) = 4 ∨ min 8 ((2 : Int) ^ n) = 8) ∧
    min 8 ((2 : Int) ^ n) ∣ (2 : Int) ^ n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 =>
      have hk : (2 : Int) ^ (k + 4) = 2 ^ k * 16 := by
        rw [Int.pow_add]; rfl
      have hpos : 0 < (2 : Int) ^ k := Int.pow_pos (by decide)
      have hmin : min 8 ((2 : Int) ^ (k + 4)) = 8 := by
        rw [hk]; omega
      rw [hmin]
      exact ⟨Or.inr (Or.inr (Or.inr rfl)), hk ▸ ⟨2 ^ k * 2, by omega⟩⟩

/-- CompCert's record invariants imply `Wf`: every composite environment of
CompCert satisfies it. -/
theorem Wf.of_rocqFields {env : CompositeEnv}
    (h : ∀ id co, env.get id = some co → RocqCompositeFields co) : env.Wf where
  blockcopyAlign id co hget := by
    obtain ⟨n, hn⟩ := (h id co hget).alignofTwoP
    rw [hn]; exact (min8_two_pow n).1
  blockcopySize id co hget := by
    obtain ⟨n, hn⟩ := (h id co hget).alignofTwoP
    have hdvd := (h id co hget).sizeofAlignof
    rw [hn] at hdvd ⊢
    rcases (min8_two_pow n).1 with h1 | h1 | h1 | h1 <;>
      exact zdivides_of_dvd (by omega) (Int.dvd_trans (min8_two_pow n).2 hdvd)
  sizeofNonneg id co hget := (h id co hget).sizeofPos

/-- The previous, unsatisfiable field set implies the current `Wf`: replacing
`byCopySizePos` by `sizeofNonneg` only weakened the hypothesis. -/
theorem Wf.of_byCopySizePos {env : CompositeEnv}
    (blockcopyAlign : ∀ id co, env.get id = some co →
      min 8 co.coAlignof = 1 ∨ min 8 co.coAlignof = 2 ∨
        min 8 co.coAlignof = 4 ∨ min 8 co.coAlignof = 8)
    (blockcopySize : ∀ id co, env.get id = some co →
      zdivides (min 8 co.coAlignof) co.coSizeof = true)
    (byCopySizePos : ∀ ty, accessMode ty = .By_copy → 0 < sizeof env ty) :
    env.Wf where
  blockcopyAlign := blockcopyAlign
  blockcopySize := blockcopySize
  sizeofNonneg id co hget := by
    have := byCopySizePos (.Tstruct id noattr) rfl
    simp only [sizeof, hget] at this
    omega

/-- `Wf` holds for the empty environment. -/
theorem Wf.empty : Wf (PTree.empty : CompositeEnv) :=
  ⟨fun _ _ h => by simp [PTree.empty, PTree.get] at h,
   fun _ _ h => by simp [PTree.empty, PTree.get] at h,
   fun _ _ h => by simp [PTree.empty, PTree.get] at h⟩

/-- The check of one composite. -/
def compositeOk (co : Composite) : Bool :=
  (min 8 co.coAlignof == 1 || min 8 co.coAlignof == 2 ||
    min 8 co.coAlignof == 4 || min 8 co.coAlignof == 8) &&
  zdivides (min 8 co.coAlignof) co.coSizeof &&
  decide (0 ≤ co.coSizeof)

theorem compositeOk_iff (co : Composite) :
    compositeOk co = true ↔
      (min 8 co.coAlignof = 1 ∨ min 8 co.coAlignof = 2 ∨
        min 8 co.coAlignof = 4 ∨ min 8 co.coAlignof = 8) ∧
      zdivides (min 8 co.coAlignof) co.coSizeof = true ∧ 0 ≤ co.coSizeof := by
  simp only [compositeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    or_assoc, and_assoc]

/-- The executable check of `Wf`: every composite of the finite `PTree`
passes `compositeOk`. -/
def wfCheck (env : CompositeEnv) : Bool :=
  (PTree.elements env).all fun entry => compositeOk entry.2

theorem wfCheck_iff (env : CompositeEnv) : wfCheck env = true ↔ env.Wf := by
  constructor
  · intro h
    have hco : ∀ id co, env.get id = some co → compositeOk co = true := by
      intro id co hget
      exact (List.all_eq_true.1 h) _ (PTree.elements_correct env id co hget)
    exact ⟨fun id co hg => ((compositeOk_iff co).1 (hco id co hg)).1,
      fun id co hg => ((compositeOk_iff co).1 (hco id co hg)).2.1,
      fun id co hg => ((compositeOk_iff co).1 (hco id co hg)).2.2⟩
  · intro h
    refine List.all_eq_true.2 fun entry hmem => ?_
    have hget := PTree.elements_complete env entry.1 entry.2 hmem
    exact (compositeOk_iff _).2 ⟨h.blockcopyAlign _ _ hget, h.blockcopySize _ _ hget,
      h.sizeofNonneg _ _ hget⟩

theorem Wf.of_wfCheck {env : CompositeEnv} (h : wfCheck env = true) : env.Wf :=
  (wfCheck_iff env).1 h

instance (env : CompositeEnv) : Decidable env.Wf :=
  decidable_of_iff _ (wfCheck_iff env)

end CompositeEnv

/-- CompCert's `sizeof_pos`: under `Wf`, every type has a nonnegative size
(absent composites have size `0`, arrays clamp their length at `0`). -/
theorem sizeof_nonneg {env : CompositeEnv} (hwf : env.Wf) (ty : CType) :
    0 ≤ sizeof env ty := by
  cases ty with
  | Tarray ty n attr =>
      simp only [sizeof]
      exact Int.mul_nonneg (sizeof_nonneg hwf ty) (Int.le_max_left 0 n)
  | Tstruct id attr | Tunion id attr =>
      simp only [sizeof]
      cases h : env.get id with
      | none => decide
      | some co => exact hwf.sizeofNonneg id co h
  | Tpointer ty attr => cases hp : Archi.ptr64 <;> simp only [sizeof, hp] <;> decide
  | Tint sz sg attr => cases sz <;> simp only [sizeof] <;> decide
  | Tfloat sz attr => cases sz <;> simp only [sizeof] <;> decide
  | Tvoid | Tlong | Tfunction => simp only [sizeof] <;> decide
termination_by ty

theorem alignofBlockcopy_1248 {env : CompositeEnv} (hwf : env.Wf) (ty : CType) :
    alignofBlockcopy env ty = 1 ∨ alignofBlockcopy env ty = 2 ∨
      alignofBlockcopy env ty = 4 ∨ alignofBlockcopy env ty = 8 := by
  cases ty with
  | Tarray ty n attr => exact alignofBlockcopy_1248 hwf ty
  | Tstruct id attr | Tunion id attr =>
      simp only [alignofBlockcopy]
      cases h : env.get id with
      | none => simp
      | some co => exact hwf.blockcopyAlign id co h
  | Tpointer ty attr => cases hp : Archi.ptr64 <;> simp [alignofBlockcopy, hp]
  | Tint sz sg attr => cases sz <;> simp [alignofBlockcopy]
  | Tfloat sz attr => cases sz <;> simp [alignofBlockcopy]
  | Tvoid | Tlong | Tfunction => simp [alignofBlockcopy]
termination_by ty

private theorem zdivides_mul_right {a b c : Int} (h : zdivides a b = true) :
    zdivides a (b * c) = true := by
  simp only [zdivides, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h ⊢
  refine ⟨h.1, ?_⟩
  rw [zmod]
  have hb : b.fmod a = 0 := h.2
  rw [Int.mul_fmod, hb]
  simp

theorem sizeof_alignofBlockcopy_compat {env : CompositeEnv} (hwf : env.Wf)
    (ty : CType) : zdivides (alignofBlockcopy env ty) (sizeof env ty) = true := by
  cases ty with
  | Tarray ty n attr =>
      simp only [alignofBlockcopy, sizeof]
      exact zdivides_mul_right (c := max 0 n) (sizeof_alignofBlockcopy_compat hwf ty)
  | Tstruct id attr | Tunion id attr =>
      simp only [alignofBlockcopy, sizeof]
      cases h : env.get id with
      | none => decide
      | some co => exact hwf.blockcopySize id co h
  | Tpointer ty attr => cases hp : Archi.ptr64 <;> simp only [alignofBlockcopy, sizeof, hp] <;> decide
  | Tint sz sg attr => cases sz <;> simp only [alignofBlockcopy, sizeof] <;> decide
  | Tfloat sz attr => cases sz <;> simp only [alignofBlockcopy, sizeof] <;> decide
  | Tvoid | Tlong | Tfunction => simp only [alignofBlockcopy, sizeof] <;> decide
termination_by ty

end CompCert
