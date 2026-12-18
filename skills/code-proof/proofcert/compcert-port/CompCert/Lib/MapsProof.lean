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
from 2026-09-01 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Lib.Maps

/-!
# Theory of `lib/Maps.v`'s `PTree`

`CompCert/Lib/Maps.lean` is deliberately kept **definitions only** (it is the
executable core of the interpreter, validated by the differential test suite);
this file holds its *theory*: the specifications of `PTree.get` / `PTree.set` /
`PTree.elements` that CompCert proves in `lib/Maps.v`.

One Lean-specific point.  `Positive` is `abbrev Positive := Nat`, whereas Coq's
`positive` has no `0`.  `Maps.lean` therefore makes `get` / `set` / `remove`
treat the key `0` as *absent* rather than as an alias of the root, which is what
keeps the tree faithful.  The visible trace of that here is `get_set_same`,
which needs `1 ≤ p`: setting the non-key `0` is a no-op, so reading it back
gives `none`.  Symmetrically `get_set_ne` and `elements_correct` need nothing at
all -- the aliasing that used to force `1 ≤ p` on them is gone.
-/

namespace CompCert
namespace PTree

variable {A : Type}

/-! ## `get` / `set` -/

/-- The key `0` is never present: it is not a `positive`. -/
theorem get_zero (m : PTree A) : get 0 m = none := by
  cases m <;> simp [get]

/-- Anything `get` finds sits at a genuine `positive` key. -/
theorem get_pos {i : Positive} {m : PTree A} {v : A} : get i m = some v → 1 ≤ i := by
  intro h
  by_cases h0 : i = 0
  · subst h0; rw [get_zero] at h; exact absurd h (by simp)
  · exact Nat.pos_of_ne_zero h0

private theorem get_set_same_aux (v : A) : ∀ (p : Nat) (m : PTree A),
    1 ≤ p → get p (set p v m) = some v := by
  intro p
  induction p using Nat.strongRecOn generalizing v with
  | _ p ih =>
    intro m hp
    rw [set.eq_def]
    by_cases h : p ≤ 1
    · have hp1 : p = 1 := by omega
      subst hp1
      cases m with
      | Leaf => simp [get]
      | Node l o r => simp [get]
    · have h2 : p / 2 < p := by omega
      have h3 : 1 ≤ p / 2 := by omega
      cases m with
      | Leaf => by_cases he : p % 2 == 0 <;> simp [h, he, get, ih _ h2 v _ h3]
      | Node l o r => by_cases he : p % 2 == 0 <;> simp [h, he, get, ih _ h2 v _ h3]

/-- `Maps.v`'s `PTree.gss`.  `1 ≤ p` because `set 0` is a no-op: `0` is not a
    `positive`. -/
theorem get_set_same {p : Positive} (hp : 1 ≤ p) (v : A) (m : PTree A) :
    get p (set p v m) = some v := get_set_same_aux v p m hp

/-- Same as `get_set_ne`, but with the keys typed as `Nat` rather than as the
    `Positive` abbreviation, which `omega` does not see through. -/
private theorem get_set_ne_aux (v : A) (q : Nat) :
    ∀ (p : Nat) (m : PTree A), p ≠ q → get p (set q v m) = get p m := by
  induction q using Nat.strongRecOn with
  | _ q ih =>
    intro p m h
    rw [set.eq_def]
    by_cases hq0 : q = 0
    · subst hq0; simp
    · by_cases hq1 : q ≤ 1
      · -- `q = 1`: only the root is touched, and `p` is not the root
        have hq1' : q = 1 := by omega
        subst hq1'
        by_cases hp1 : p ≤ 1
        · have hp0 : p = 0 := by omega
          subst hp0
          cases m <;> simp [get]
        · cases m <;> simp [hp1, get]
      · -- `q ≥ 2`: the root is untouched
        have hqq : q / 2 < q := by omega
        by_cases hp1 : p ≤ 1
        · cases m <;> by_cases he : q % 2 == 0 <;>
            simp only [beq_iff_eq] at he <;> simp [hq1, hp1, he, get]
        · have hd : ∀ (t : PTree A), p % 2 = q % 2 →
              get (p / 2) (set (q / 2) v t) = get (p / 2) t :=
            fun t hpar => ih (q / 2) hqq (p / 2) t (by omega)
          cases m with
          | Leaf =>
            by_cases he : q % 2 == 0 <;> by_cases hf : p % 2 == 0 <;>
              simp only [beq_iff_eq] at he hf <;> simp [hq1, hp1, he, hf, get] <;>
              rw [hd _ (by omega)] <;> simp [get]
          | Node l o r =>
            by_cases he : q % 2 == 0 <;> by_cases hf : p % 2 == 0 <;>
              simp only [beq_iff_eq] at he hf <;> simp [hq1, hp1, he, hf, get] <;>
              rw [hd _ (by omega)] <;> simp [get]

/-- `Maps.v`'s `PTree.gso`.  No side condition: with `0` treated as absent,
    distinct keys really are distinct slots. -/
theorem get_set_ne {p q : Positive} (h : p ≠ q) (v : A) (m : PTree A) :
    get p (set q v m) = get p m :=
  get_set_ne_aux v q p m h

private theorem get_remove_same_aux : ∀ (p : Nat) (m : PTree A),
    get p (remove p m) = none := by
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
      intro m
      cases m with
      | Leaf => simp [remove, get]
      | Node left value right =>
          by_cases hp : p ≤ 1
          · by_cases hz : p = 0 <;> simp [remove, get, hp, hz]
          · have hlt : p / 2 < p := Nat.div_lt_self (by omega) (by omega)
            by_cases heven : p % 2 = 0 <;>
              simp [remove, get, hp, heven, ih (p / 2) hlt]

theorem get_remove_same (p : Positive) (m : PTree A) :
    get p (remove p m) = none := get_remove_same_aux p m

private theorem get_remove_ne_aux (q : Nat) : ∀ (p : Nat) (m : PTree A),
    p ≠ q → get p (remove q m) = get p m := by
  induction q using Nat.strongRecOn with
  | _ q ih =>
      intro p m hne
      cases m with
      | Leaf => simp [remove, get]
      | Node left value right =>
          by_cases hq : q ≤ 1
          · by_cases hq0 : q = 0
            · subst q; simp [remove]
            · have hq1 : q = 1 := by omega
              subst q
              by_cases hp : p ≤ 1
              · have hp0 : p = 0 := by omega
                subst p
                simp [remove, get]
              · simp [remove, get, hp]
          · by_cases hp : p ≤ 1
            · by_cases heven : q % 2 = 0 <;> simp [remove, get, hq, hp, heven]
            · have hlt : q / 2 < q := Nat.div_lt_self (by omega) (by omega)
              by_cases hqe : q % 2 = 0 <;> by_cases hpe : p % 2 = 0 <;>
                simp [remove, get, hq, hp, hqe, hpe] <;>
                rw [ih (q / 2) hlt (p / 2) _ (by omega)]

theorem get_remove_ne {p q : Positive} (h : p ≠ q) (m : PTree A) :
    get p (remove q m) = get p m := get_remove_ne_aux q p m h

/-! ## `elements`

    `xelements m mask acc k` emits, for every local key `p ≥ 1` of `m`, the
    global key `mask * p + acc`, and prepends the result onto `k`.  `elements`
    is `xelements m 1 0 []`, so the global key of a local key `p` is `p`. -/

private theorem mask_mul_two (mask q : Nat) : mask * (2 * q) = 2 * mask * q := by
  simp [Nat.mul_comm, Nat.mul_left_comm]

private theorem mask_mul_two_succ (mask q acc : Nat) :
    mask * (2 * q + 1) + acc = 2 * mask * q + (acc + mask) := by
  rw [Nat.mul_add, Nat.mul_one, mask_mul_two]
  generalize 2 * mask * q = t
  omega

/-- The key arithmetic of the radix tree: reading `Node l o r` at the global key
    `mask * p + acc` is reading `o` at `p = 1`, `l` at the even keys `p = 2 * q`
    (global key `(2 * mask) * q + acc`) and `r` at the odd keys `p = 2 * q + 1`
    (global key `(2 * mask) * q + (acc + mask)`). -/
private theorem get_node_iff (l r : PTree A) (o : Option A) (mask acc i : Nat) (v : A) :
    (∃ p, 1 ≤ p ∧ i = mask * p + acc ∧ get p (.Node l o r) = some v) ↔
      ((∃ q, 1 ≤ q ∧ i = 2 * mask * q + acc ∧ get q l = some v)
        ∨ (o = some v ∧ i = mask + acc)
        ∨ (∃ q, 1 ≤ q ∧ i = 2 * mask * q + (acc + mask) ∧ get q r = some v)) := by
  constructor
  · rintro ⟨p, hp, rfl, hg⟩
    by_cases h1 : p ≤ 1
    · have hp1 : p = 1 := by omega
      subst hp1
      simp [get] at hg
      exact Or.inr (Or.inl ⟨hg, by simp⟩)
    · by_cases he : p % 2 = 0
      · obtain ⟨q, rfl⟩ : ∃ q, p = 2 * q := ⟨p / 2, by omega⟩
        have hdiv : 2 * q / 2 = q := by omega
        refine Or.inl ⟨q, by omega, by rw [mask_mul_two], ?_⟩
        simpa [get, h1, he, hdiv] using hg
      · obtain ⟨q, rfl⟩ : ∃ q, p = 2 * q + 1 := ⟨p / 2, by omega⟩
        have hdiv : (2 * q + 1) / 2 = q := by omega
        have hmod : (2 * q + 1) % 2 = 1 := by omega
        refine Or.inr (Or.inr ⟨q, by omega, by rw [mask_mul_two_succ], ?_⟩)
        simpa [get, h1, hmod, hdiv] using hg
  · rintro (⟨q, hq, rfl, hg⟩ | ⟨hg, rfl⟩ | ⟨q, hq, rfl, hg⟩)
    · refine ⟨2 * q, by omega, by rw [mask_mul_two], ?_⟩
      have hdiv : 2 * q / 2 = q := by omega
      have hmod : (2 * q) % 2 = 0 := by omega
      have hle : ¬ (2 * q ≤ 1) := by omega
      simp [get, hmod, hdiv, hg, hle]
    · exact ⟨1, by omega, by simp, by simp [get, hg]⟩
    · refine ⟨2 * q + 1, by omega, by rw [mask_mul_two_succ], ?_⟩
      have hdiv : (2 * q + 1) / 2 = q := by omega
      have hmod : (2 * q + 1) % 2 = 1 := by omega
      have hle : ¬ (2 * q + 1 ≤ 1) := by omega
      simp [get, hmod, hdiv, hg, hle]

/-- Full specification of `Maps.v`'s `PTree.xelements`: `xelements m mask acc k`
    holds exactly the bindings of `m`, each local key `p ≥ 1` relabelled to
    `mask * p + acc`, followed by `k`. -/
private theorem xelements_spec (m : PTree A) (i : Positive) (v : A) :
    ∀ (mask acc : Nat) (k : List (Positive × A)),
      ((i, v) ∈ xelements m mask acc k ↔
        ((∃ p, 1 ≤ p ∧ i = mask * p + acc ∧ get p m = some v) ∨ (i, v) ∈ k)) := by
  induction m with
  | Leaf => intro mask acc k; simp [xelements, get]
  | Node l o r ihl ihr =>
    intro mask acc k
    cases o with
    | none =>
      show ((i, v) ∈ xelements l (2 * mask) acc (xelements r (2 * mask) (acc + mask) k) ↔ _)
      rw [ihl, ihr, get_node_iff]
      grind
    | some x =>
      show ((i, v) ∈ xelements l (2 * mask) acc
        ((mask + acc, x) :: xelements r (2 * mask) (acc + mask) k) ↔ _)
      rw [ihl, get_node_iff]
      simp only [List.mem_cons, Prod.mk.injEq, ihr]
      grind

/-- Specialisation of `xelements_spec` to `elements` (`mask = 1`, `acc = 0`,
    `k = []`): `elements m` is exactly the graph of `get · m`. -/
theorem mem_elements_iff (m : PTree A) (i : Positive) (v : A) :
    (i, v) ∈ elements m ↔ get i m = some v := by
  show ((i, v) ∈ xelements m 1 0 [] ↔ _)
  rw [xelements_spec]
  constructor
  · rintro (⟨p, hp, rfl, hg⟩ | h)
    · simpa using hg
    · exact absurd h (List.not_mem_nil)
  · intro hg
    exact Or.inl ⟨i, get_pos hg, by simp, hg⟩

/-- Keys in `elements` are genuine `positive`s: `0` never occurs. -/
theorem elements_keys_pos (m : PTree A) (i : Positive) (v : A) :
    (i, v) ∈ elements m → 1 ≤ i := fun h => get_pos ((mem_elements_iff m i v).1 h)

/-- `Maps.v`'s `PTree.elements_complete`. -/
theorem elements_complete (m : PTree A) (i : Positive) (v : A) :
    (i, v) ∈ elements m → get i m = some v := (mem_elements_iff m i v).1

/-- `Maps.v`'s `PTree.elements_correct`. -/
theorem elements_correct (m : PTree A) (i : Positive) (v : A) :
    get i m = some v → (i, v) ∈ elements m := (mem_elements_iff m i v).2

private theorem get_xmap (f : Positive → A → B) (m : PTree A)
    (key mask acc : Nat) :
    get key (xmap f m mask acc) =
      (get key m).map (f (mask * key + acc)) := by
  induction key using Nat.strongRecOn generalizing m mask acc with
  | ind key ih =>
      cases m with
      | Leaf => simp [xmap, get]
      | Node left value right =>
          by_cases hsmall : key ≤ 1
          · by_cases hzero : key = 0
            · subst key
              simp [xmap, get]
            · have hone : key = 1 := by omega
              subst key
              simp [xmap, get]
          · have hkey : 1 < key := by omega
            have hlt : key / 2 < key := Nat.div_lt_self (by omega) (by omega)
            by_cases heven : key % 2 = 0
            · rw [show get key (xmap f (.Node left value right) mask acc) =
                  get (key / 2) (xmap f left (2 * mask) acc) by
                    simp [xmap, get, hsmall, heven]]
              rw [ih (key / 2) hlt]
              rw [show get key (.Node left value right) = get (key / 2) left by
                    simp [get, hsmall, heven]]
              congr 2
              have hkeyeq : key = 2 * (key / 2) := by
                have hmod := (Nat.mod_add_div key 2).symm
                omega
              rw [hkeyeq]
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            · have hodd : key % 2 = 1 :=
                (Nat.mod_two_eq_zero_or_one key).resolve_left heven
              rw [show get key (xmap f (.Node left value right) mask acc) =
                  get (key / 2) (xmap f right (2 * mask) (acc + mask)) by
                    simp [xmap, get, hsmall, heven]]
              rw [ih (key / 2) hlt]
              rw [show get key (.Node left value right) = get (key / 2) right by
                    simp [get, hsmall, heven]]
              congr 2
              have hkeyeq : key = 2 * (key / 2) + 1 := by
                have hmod := (Nat.mod_add_div key 2).symm
                omega
              calc
                2 * mask * (key / 2) + (acc + mask) =
                    mask * (2 * (key / 2) + 1) + acc := by
                      simp only [Nat.mul_add, Nat.mul_one]
                      ac_rfl
                _ = mask * key + acc := by
                      congr 2
                      exact hkeyeq.symm

/-- Lookup commutes with CompCert's key-aware `PTree.map`. -/
theorem get_map (f : Positive → A → B) (m : PTree A) (key : Positive) :
    (m.map f).get key = (m.get key).map (f key) := by
  simpa [map] using get_xmap f m key 1 0

end PTree
end CompCert
