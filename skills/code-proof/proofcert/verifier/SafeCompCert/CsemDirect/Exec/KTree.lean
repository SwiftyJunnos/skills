/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Lib.Maps

/-!
# Radix-tree operations for the kernel (`ptGetK`, `ptSetK`, `zIndexK`)

Track compile-perf, sub-track execkernel (notes `docs/agents/compile-perf/execkernel.md`).

The interpreter's runs are evaluated by the kernel (`decide +kernel`), where the port's `PTree.get` and
`PTree.set` are slow: a level of `PTree.get` (structural recursion compiled with `PTree.brecOn`) unfolds the
functional, its matcher, `PTree.casesOn`, and two `if`s, each of which goes through `ite`, `dite`,
`Decidable.decide`, the instance (`Nat.decLe`, `instDecidableEqNat`, `instBEqOfDecidableEq`, …), `Bool.casesOn`
and `Bool.rec`; `PTree.set` is well-founded recursion (`WellFounded.Nat.fix`), and the structural
`Exec.ptSetF` by a fuel adds the fuel's `Nat.rec`.  The versions here are written with the recursors
directly: a level is one `PTree.rec` (or `Nat.rec`) iota step and `Bool.rec` on the GMP-accelerated
`Nat.ble`, `Nat.beq`, `Nat.mod`, `Nat.div`.

The code generator does not compile recursors, so each definition is `noncomputable` and carries a
`@[csimp]` theorem, the proved equation to the port's function (`ptGetK_eq : @ptGetK = @PTree.get`, …):
compiled code (the elaborators that compute checkpoints) runs the port's function, the kernel evaluates
these.  The equations are also what the proofs use (`ptGetK_eq`, `ptSetK_eq`, `zIndexK_eq`).
-/

namespace SafeCompCert.CsemDirect.Exec

open CompCert


theorem ble_one_of_le {p : Nat} (h : p ≤ 1) : Nat.ble p 1 = true := Nat.ble_eq.mpr h

theorem ble_one_of_not_le {p : Nat} (h : ¬ p ≤ 1) : Nat.ble p 1 = false := by
  cases h' : Nat.ble p 1
  · rfl
  · exact absurd (Nat.ble_eq.mp h') h

theorem beq_of_eq' {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

theorem beq_of_ne' {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

theorem beqP_iff {a b : Nat} : ((a == b) = true) ↔ a = b := beq_iff_eq

/-- `PTree.get` with the recursors (the kernel's version; equal to `PTree.get`, `ptGetK_eq`). -/
noncomputable def ptGetK {A : Type} (p : Positive) (t : PTree A) : Option A :=
  PTree.rec (motive := fun _ => Nat → Option A) (fun _ => none)
    (fun _ o _ gl gr q =>
      Bool.rec (motive := fun _ => Option A)
        (Bool.rec (motive := fun _ => Option A) (gr (Nat.div q 2)) (gl (Nat.div q 2))
          (Nat.beq (Nat.mod q 2) 0))
        (Bool.rec (motive := fun _ => Option A) o none (Nat.beq q 0))
        (Nat.ble q 1)) t p

theorem ptGetK_eq_get {A : Type} : ∀ (t : PTree A) (p : Positive), ptGetK p t = PTree.get p t
  | .Leaf, p => by rw [PTree.get.eq_1]; rfl
  | .Node l o r, p => by
      rw [PTree.get.eq_2]
      show Bool.rec (motive := fun _ => Option A)
        (Bool.rec (motive := fun _ => Option A) (ptGetK (Nat.div p 2) r) (ptGetK (Nat.div p 2) l)
          (Nat.beq (Nat.mod p 2) 0))
        (Bool.rec (motive := fun _ => Option A) o none (Nat.beq p 0))
        (Nat.ble p 1) = _
      rw [ptGetK_eq_get l, ptGetK_eq_get r]
      by_cases h1 : p ≤ 1
      · rw [ble_one_of_le h1]
        simp only [h1, ↓reduceIte]
        by_cases h0 : p = 0
        · subst h0; rfl
        · rw [beq_of_ne' h0]
          simp only [beqP_iff, h0, ↓reduceIte]
      · rw [ble_one_of_not_le h1]
        simp only [h1, ↓reduceIte]
        by_cases h2 : p % 2 = 0
        · rw [show Nat.beq (Nat.mod p 2) 0 = true from beq_of_eq' h2]
          simp only [beqP_iff, h2, ↓reduceIte]; rfl
        · rw [show Nat.beq (Nat.mod p 2) 0 = false from beq_of_ne' h2]
          simp only [beqP_iff, h2, ↓reduceIte]; rfl

@[csimp] theorem ptGetK_eq : @ptGetK = @PTree.get := by
  funext A p t
  exact ptGetK_eq_get t p

/-- The path of a single key `q` in an empty tree, by recursion on a fuel `n` (one level per unit; when the
fuel runs out, `PTree.set` itself, so that the value never depends on the fuel, `mkPathK_eq`). -/
noncomputable def mkPathK {A : Type} (v : A) (n : Nat) (p : Positive) : PTree A :=
  Nat.rec (motive := fun _ => Nat → PTree A) (fun q => PTree.set q v .Leaf)
    (fun _ ih q =>
      Bool.rec (motive := fun _ => PTree A)
        (Bool.rec (motive := fun _ => PTree A) (.Node .Leaf none (ih (Nat.div q 2)))
          (.Node (ih (Nat.div q 2)) none .Leaf) (Nat.beq (Nat.mod q 2) 0))
        (Bool.rec (motive := fun _ => PTree A) (.Node .Leaf (some v) .Leaf) .Leaf (Nat.beq q 0))
        (Nat.ble q 1)) n p

theorem mkPathK_eq {A : Type} (v : A) : ∀ (n : Nat) (p : Positive), mkPathK v n p = PTree.set p v .Leaf
  | 0, _ => rfl
  | n + 1, p => by
      rw [PTree.set.eq_1]
      show Bool.rec (motive := fun _ => PTree A)
        (Bool.rec (motive := fun _ => PTree A) (.Node .Leaf none (mkPathK v n (Nat.div p 2)))
          (.Node (mkPathK v n (Nat.div p 2)) none .Leaf) (Nat.beq (Nat.mod p 2) 0))
        (Bool.rec (motive := fun _ => PTree A) (.Node .Leaf (some v) .Leaf) .Leaf (Nat.beq p 0))
        (Nat.ble p 1) = _
      rw [mkPathK_eq v n]
      by_cases h1 : p ≤ 1
      · rw [ble_one_of_le h1]
        simp only [h1, ↓reduceDIte]
        by_cases h0 : p = 0
        · subst h0; rfl
        · rw [beq_of_ne' h0]
          simp only [beqP_iff, h0, ↓reduceIte]
      · rw [ble_one_of_not_le h1]
        simp only [h1, ↓reduceDIte]
        by_cases h2 : p % 2 = 0
        · rw [show Nat.beq (Nat.mod p 2) 0 = true from beq_of_eq' h2]
          simp only [beqP_iff, h2, ↓reduceIte]; rfl
        · rw [show Nat.beq (Nat.mod p 2) 0 = false from beq_of_ne' h2]
          simp only [beqP_iff, h2, ↓reduceIte]; rfl

/-- `PTree.set` with the recursors (the kernel's version; equal to `PTree.set`, `ptSetK_eq`). A key that
leaves the tree continues as a fresh path (`mkPathK`, with the key itself as fuel: enough levels for any
key, since each level halves it). -/
noncomputable def ptSetK {A : Type} (p : Positive) (v : A) (t : PTree A) : PTree A :=
  PTree.rec (motive := fun _ => Nat → PTree A) (fun q => mkPathK v q q)
    (fun l o r sl sr q =>
      Bool.rec (motive := fun _ => PTree A)
        (Bool.rec (motive := fun _ => PTree A) (.Node l o (sr (Nat.div q 2)))
          (.Node (sl (Nat.div q 2)) o r) (Nat.beq (Nat.mod q 2) 0))
        (Bool.rec (motive := fun _ => PTree A) (.Node l (some v) r) (.Node l o r) (Nat.beq q 0))
        (Nat.ble q 1)) t p

theorem ptSetK_eq_set {A : Type} (v : A) : ∀ (t : PTree A) (p : Positive), ptSetK p v t = PTree.set p v t
  | .Leaf, p => mkPathK_eq v p p
  | .Node l o r, p => by
      rw [PTree.set.eq_2]
      show Bool.rec (motive := fun _ => PTree A)
        (Bool.rec (motive := fun _ => PTree A) (.Node l o (ptSetK (Nat.div p 2) v r))
          (.Node (ptSetK (Nat.div p 2) v l) o r) (Nat.beq (Nat.mod p 2) 0))
        (Bool.rec (motive := fun _ => PTree A) (.Node l (some v) r) (.Node l o r) (Nat.beq p 0))
        (Nat.ble p 1) = _
      rw [ptSetK_eq_set v l, ptSetK_eq_set v r]
      by_cases h1 : p ≤ 1
      · rw [ble_one_of_le h1]
        simp only [h1, ↓reduceDIte]
        by_cases h0 : p = 0
        · subst h0; rfl
        · rw [beq_of_ne' h0]
          simp only [beqP_iff, h0, ↓reduceIte]
      · rw [ble_one_of_not_le h1]
        simp only [h1, ↓reduceDIte]
        by_cases h2 : p % 2 = 0
        · rw [show Nat.beq (Nat.mod p 2) 0 = true from beq_of_eq' h2]
          simp only [beqP_iff, h2, ↓reduceIte]; rfl
        · rw [show Nat.beq (Nat.mod p 2) 0 = false from beq_of_ne' h2]
          simp only [beqP_iff, h2, ↓reduceIte]; rfl

@[csimp] theorem ptSetK_eq : @ptSetK = @PTree.set := by
  funext A p v t
  exact ptSetK_eq_set v t p

/-- `zIndex` with the recursors (equal to `zIndex`, `zIndexK_eq`). -/
noncomputable def zIndexK (z : Int) : Positive :=
  Int.rec (motive := fun _ => Nat)
    (fun n => Bool.rec (motive := fun _ => Nat) (Nat.mul 2 n) 1 (Nat.beq n 0))
    (fun n => Nat.add (Nat.mul 2 (Nat.succ n)) 1) z

theorem zIndexK_eq_zIndex : ∀ (z : Int), zIndexK z = zIndex z
  | .ofNat n => by
      show Bool.rec (motive := fun _ => Nat) (Nat.mul 2 n) 1 (Nat.beq n 0) = _
      by_cases h : n = 0
      · subst h; rfl
      · rw [beq_of_ne' h]
        have h1 : ¬ (((n : Int) == 0) = true) := by simp; omega
        have h2 : (n : Int) > 0 := by omega
        show Nat.mul 2 n = zIndex (n : Int)
        unfold zIndex
        simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
        simp
  | .negSucc n => by
      show Nat.add (Nat.mul 2 (Nat.succ n)) 1 = _
      have h1 : ¬ ((Int.negSucc n == 0) = true) := by simp
      have h2 : ¬ (Int.negSucc n > 0) := by simp
      unfold zIndex
      simp only [h1, h2, ↓reduceIte, Int.neg_negSucc]
      show 2 * (n + 1) + 1 = 2 * (((n + 1 : Nat) : Int)).toNat + 1
      simp

@[csimp] theorem zIndexK_eq : @zIndexK = @zIndex := by
  funext z
  exact zIndexK_eq_zIndex z

/-- `PMap.get` through `ptGetK`. -/
noncomputable def pmGetK {A : Type} (p : Positive) (m : PMap A) : A :=
  Option.rec (motive := fun _ => A) m.default (fun a => a) (ptGetK p m.tree)

theorem pmGetK_eq_get {A : Type} (p : Positive) (m : PMap A) : pmGetK p m = PMap.get p m := by
  unfold pmGetK PMap.get
  rw [ptGetK_eq_get]
  cases m.tree.get p <;> rfl

@[csimp] theorem pmGetK_eq : @pmGetK = @PMap.get := by
  funext A p m
  exact pmGetK_eq_get p m

/-- `ZMap.get` through `ptGetK` and `zIndexK`. -/
noncomputable def zmGetK {A : Type} (z : Int) (m : ZMap A) : A := pmGetK (zIndexK z) m

theorem zmGetK_eq_get {A : Type} (z : Int) (m : ZMap A) : zmGetK z m = ZMap.get z m := by
  unfold zmGetK ZMap.get
  rw [pmGetK_eq_get, zIndexK_eq_zIndex]

@[csimp] theorem zmGetK_eq : @zmGetK = @ZMap.get := by
  funext A z m
  exact zmGetK_eq_get z m

/-- `PMap.set` through `ptSetK`. -/
noncomputable def pmSetK {A : Type} (p : Positive) (v : A) (m : PMap A) : PMap A := ⟨m.default, ptSetK p v m.tree⟩

theorem pmSetK_eq_set {A : Type} (p : Positive) (v : A) (m : PMap A) : pmSetK p v m = PMap.set p v m := by
  unfold pmSetK PMap.set
  rw [ptSetK_eq_set]

@[csimp] theorem pmSetK_eq : @pmSetK = @PMap.set := by
  funext A p v m
  exact pmSetK_eq_set p v m

end SafeCompCert.CsemDirect.Exec
