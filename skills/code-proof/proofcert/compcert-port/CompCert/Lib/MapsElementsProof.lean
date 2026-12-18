/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`lib/Maps.v` of CompCert 3.17.

Original notice of CompCert 3.17 `lib/Maps.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*     Xavier Leroy and Damien Doligez, INRIA Paris-Rocquencourt       *)
(*     Andrew W. Appel, Princeton University                           *)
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
import CompCert.Lib.MapsProof

namespace CompCert
namespace PTree

variable {A : Type}

private theorem xelementsAffine (m : PTree A) (mask acc : Nat)
    (k : List (Positive × A)) :
    PTree.xelements m mask acc k =
      (PTree.xelements m 1 0 []).map
        (fun iv => (mask * iv.1 + acc, iv.2)) ++ k := by
  induction m generalizing mask acc k with
  | Leaf => simp [PTree.xelements]
  | Node l o r ihl ihr =>
      cases o with
      | none =>
          change PTree.xelements l (2 * mask) acc
              (PTree.xelements r (2 * mask) (acc + mask) k) =
            List.map (fun iv => (mask * iv.1 + acc, iv.2))
              (PTree.xelements l 2 0 (PTree.xelements r 2 1 [])) ++ k
          have hbase : PTree.xelements l 2 0 (PTree.xelements r 2 1 []) =
              List.map (fun iv => (2 * iv.1, iv.2)) (PTree.xelements l 1 0 []) ++
              List.map (fun iv => (2 * iv.1 + 1, iv.2)) (PTree.xelements r 1 0 []) := by
            rw [ihl, ihr]
            simp
          rw [ihl, ihr, hbase]
          simp only [List.map_append, List.map_map, List.append_assoc]
          have hl : List.map (fun iv => (2 * mask * iv.1 + acc, iv.2))
                (PTree.xelements l 1 0 []) =
              List.map ((fun iv => (mask * iv.1 + acc, iv.2)) ∘
                fun iv => (2 * iv.1, iv.2)) (PTree.xelements l 1 0 []) := by
            apply List.map_congr_left
            intro iv hiv
            rcases iv with ⟨i, x⟩
            simp only [Function.comp_apply]
            congr 1
            simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          have hr : List.map (fun iv => (2 * mask * iv.1 + (acc + mask), iv.2))
                (PTree.xelements r 1 0 []) =
              List.map ((fun iv => (mask * iv.1 + acc, iv.2)) ∘
                fun iv => (2 * iv.1 + 1, iv.2)) (PTree.xelements r 1 0 []) := by
            apply List.map_congr_left
            intro iv hiv
            rcases iv with ⟨i, x⟩
            simp only [Function.comp_apply]
            congr 1
            simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          rw [hl, hr]
      | some v =>
          change PTree.xelements l (2 * mask) acc
              ((mask + acc, v) :: PTree.xelements r (2 * mask) (acc + mask) k) =
            List.map (fun iv => (mask * iv.1 + acc, iv.2))
              (PTree.xelements l 2 0 ((1, v) :: PTree.xelements r 2 1 [])) ++ k
          have hbase : PTree.xelements l 2 0 ((1, v) :: PTree.xelements r 2 1 []) =
              List.map (fun iv => (2 * iv.1, iv.2)) (PTree.xelements l 1 0 []) ++
              (1, v) :: List.map (fun iv => (2 * iv.1 + 1, iv.2))
                (PTree.xelements r 1 0 []) := by
            rw [ihl, ihr]
            simp
          rw [ihl, ihr, hbase]
          simp only [List.map_append, List.map_map, List.map_cons, List.append_assoc]
          have hl : List.map (fun iv => (2 * mask * iv.1 + acc, iv.2))
                (PTree.xelements l 1 0 []) =
              List.map ((fun iv => (mask * iv.1 + acc, iv.2)) ∘
                fun iv => (2 * iv.1, iv.2)) (PTree.xelements l 1 0 []) := by
            apply List.map_congr_left
            intro iv hiv
            rcases iv with ⟨i, x⟩
            simp only [Function.comp_apply]
            congr 1
            simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          have hr : List.map (fun iv => (2 * mask * iv.1 + (acc + mask), iv.2))
                (PTree.xelements r 1 0 []) =
              List.map ((fun iv => (mask * iv.1 + acc, iv.2)) ∘
                fun iv => (2 * iv.1 + 1, iv.2)) (PTree.xelements r 1 0 []) := by
            apply List.map_congr_left
            intro iv hiv
            rcases iv with ⟨i, x⟩
            simp only [Function.comp_apply]
            congr 1
            simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          rw [hl, hr]
          simp

private theorem nodupMapOfInjective {B : Type} {xs : List A} (f : A → B)
    (hf : Function.Injective f) (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.nodup_cons] at h
      apply List.Pairwise.cons
      · intro y hy heq
        simp only [List.mem_map] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        have hxz := hf heq
        subst z
        exact h.1 hz
      · exact ih h.2

private theorem evenNeOdd (a b : Nat) : 2 * a ≠ 2 * b + 1 := by omega
private theorem evenPosNeOne (a : Nat) (h : 1 ≤ a) : 2 * a ≠ 1 := by omega
private theorem oddPosNeOne (a : Nat) (h : 1 ≤ a) : 2 * a + 1 ≠ 1 := by omega

private theorem nodupEvenKeys {xs : List (Positive × A)}
    (h : (xs.map Prod.fst).Nodup) :
    ((xs.map (fun iv => (2 * iv.1, iv.2))).map Prod.fst).Nodup := by
  have hout := nodupMapOfInjective (fun i : Positive => 2 * i)
    (by
      intro a b heq
      dsimp at heq
      exact Nat.mul_left_cancel (by decide) heq) h
  have hfun : (Prod.fst ∘ fun iv : Positive × A => (2 * iv.1, iv.2)) =
      ((fun i : Positive => 2 * i) ∘ Prod.fst) := by
    funext iv
    rfl
  rw [List.map_map, hfun, ← List.map_map]
  exact hout

private theorem nodupOddKeys {xs : List (Positive × A)}
    (h : (xs.map Prod.fst).Nodup) :
    ((xs.map (fun iv => (2 * iv.1 + 1, iv.2))).map Prod.fst).Nodup := by
  have hout := nodupMapOfInjective (fun i : Positive => 2 * i + 1)
    (by
      intro a b heq
      dsimp at heq
      exact Nat.mul_left_cancel (by decide) (Nat.add_right_cancel heq)) h
  have hfun : (Prod.fst ∘ fun iv : Positive × A => (2 * iv.1 + 1, iv.2)) =
      ((fun i : Positive => 2 * i + 1) ∘ Prod.fst) := by
    funext iv
    rfl
  rw [List.map_map, hfun, ← List.map_map]
  exact hout

private theorem evenKeysDisjointOddKeys (xs ys : List (Positive × A)) :
    ∀ x, x ∈ xs.map (fun iv => 2 * iv.1) →
      ∀ y, y ∈ ys.map (fun iv => 2 * iv.1 + 1) → x ≠ y := by
  intro x hx y hy hxy
  simp only [List.mem_map] at hx hy
  obtain ⟨px, hpx, hx⟩ := hx
  obtain ⟨py, hpy, hy⟩ := hy
  apply evenNeOdd px.1 py.1
  exact hx.trans (hxy.trans hy.symm)

theorem elementsKeysNodup (m : PTree A) :
    ((PTree.elements m).map Prod.fst).Nodup := by
  induction m with
  | Leaf => simp [PTree.elements, PTree.xelements]
  | Node l o r ihl ihr =>
      cases o with
      | none =>
          have hexpand : PTree.elements (.Node l none r) =
              (PTree.elements l).map (fun iv => (2 * iv.1, iv.2)) ++
              (PTree.elements r).map (fun iv => (2 * iv.1 + 1, iv.2)) := by
            change PTree.xelements l 2 0 (PTree.xelements r 2 1 []) = _
            have hl := xelementsAffine l 2 0 (PTree.xelements r 2 1 [])
            have hr := xelementsAffine r 2 1 []
            rw [hl, hr]
            simp [PTree.elements, List.map_append, List.map_map,
              Function.comp_apply]
          rw [hexpand, List.map_append, List.map_map, List.map_map]
          rw [List.nodup_append]
          refine ⟨?_, ?_, ?_⟩
          · simpa only [List.map_map, Function.comp_apply] using nodupEvenKeys ihl
          · simpa only [List.map_map, Function.comp_apply] using nodupOddKeys ihr
          · intro x hx y hy hxy
            simp only [List.mem_map] at hx hy
            obtain ⟨a, ha, hax⟩ := hx
            obtain ⟨b, hb, hby⟩ := hy
            apply evenNeOdd a.1 b.1
            change 2 * a.1 = x at hax
            change 2 * b.1 + 1 = y at hby
            exact hax.trans (hxy.trans hby.symm)
      | some v =>
          have hexpand : PTree.elements (.Node l (some v) r) =
              (PTree.elements l).map (fun iv => (2 * iv.1, iv.2)) ++
              (1, v) :: (PTree.elements r).map (fun iv => (2 * iv.1 + 1, iv.2)) := by
            change PTree.xelements l 2 0 ((1, v) :: PTree.xelements r 2 1 []) = _
            have hl := xelementsAffine l 2 0 ((1, v) :: PTree.xelements r 2 1 [])
            have hr := xelementsAffine r 2 1 []
            rw [hl, hr]
            simp [PTree.elements, List.map_append, List.map_map,
              Function.comp_apply]
          rw [hexpand, List.map_append, List.map_map, List.map_cons,
            List.map_map]
          rw [List.nodup_append]
          refine ⟨?_, ?_, ?_⟩
          · simpa only [List.map_map, Function.comp_apply] using nodupEvenKeys ihl
          · simp only [List.nodup_cons]
            refine ⟨?_, ?_⟩
            · intro hmem
              simp only [List.mem_map] at hmem
              obtain ⟨a, ha, heq⟩ := hmem
              have hpos := PTree.elements_keys_pos r a.1 a.2 ha
              change 2 * a.1 + 1 = 1 at heq
              exact oddPosNeOne a.1 hpos heq
            · simpa only [List.map_map, Function.comp_apply] using nodupOddKeys ihr
          · intro x hx y hy
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · intro hxone
              simp only [List.mem_map] at hx
              obtain ⟨a, ha, heq⟩ := hx
              have hpos := PTree.elements_keys_pos l a.1 a.2 ha
              change 2 * a.1 = x at heq
              exact evenPosNeOne a.1 hpos (heq.trans hxone)
            · intro hxy
              simp only [List.mem_map] at hx hy
              obtain ⟨a, ha, hax⟩ := hx
              obtain ⟨b, hb, hby⟩ := hy
              apply evenNeOdd a.1 b.1
              change 2 * a.1 = x at hax
              change 2 * b.1 + 1 = _ at hby
              exact hax.trans (hxy.trans hby.symm)

end PTree
end CompCert
