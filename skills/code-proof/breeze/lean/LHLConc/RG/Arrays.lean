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
  Shared arrays in rely-guarantee derivations: ranges of cells a thread
  owns.

  Threads that work on disjoint parts of one array (both halves of
  parallel quicksort, the two ranges of `RG/TestRec.lean`) rely on the
  others leaving their range alone and guarantee they leave the rest
  alone.  The two actions, for an array `a` and a closed range
  `[lo, hi]` of `Int` indices:

  - `Act.keepCells a lo hi`: `a`'s length and the cells of `[lo, hi]`
    stay (a rely);
  - `Act.onlyCells a lo hi`: `a`'s length and the cells outside
    `[lo, hi]` stay (a guarantee).

  Over a cell `cellOf γ a k`, the release's normal form
  `(γ.arrs a)[k.toNat]?.getD 0` (`LHL/Lib/Data.lean`), at indices
  `k ≥ 0`.  Disjoint ranges: one thread's `onlyCells` is within the
  other's `keepCells` (`onlyCells_le_keepCells`); nested ranges, as a
  recursive call's: `keepCells_mono`, `onlyCells_mono`; a store into the
  range is an `onlyCells` step (`Guar.store_onlyCells`), whose cells
  `cellOf_set_self`, `cellOf_set_ne` compute.  Other arrays and scalars
  are framed with `⊓ Act.arrSame b ⊓ Act.varSame n`.

  An array read in bounds evaluates by `LHL.Lib.evalExpr_aread_of_lt`.
-/
import LHLConc.RG.Triple
import LHL.Lib.Data

namespace LHL.Conc.RG

open LHL LHL.Conc

variable {Gh : Type}

/-- The cell `k` of array `a`: `0` out of range. -/
abbrev cellOf (γ : GlobalState) (a : GAVar) (k : Int) : Int := (γ.arrs a)[k.toNat]?.getD 0

namespace Act

/-- `a`'s length and its cells in `[lo, hi]` stay. -/
def keepCells (a : GAVar) (lo hi : Int) : Act Gh := fun _ γ _ γ' =>
  (γ'.arrs a).length = (γ.arrs a).length ∧
    ∀ k, 0 ≤ k → lo ≤ k → k ≤ hi → cellOf γ' a k = cellOf γ a k

/-- `a`'s length and its cells outside `[lo, hi]` stay. -/
def onlyCells (a : GAVar) (lo hi : Int) : Act Gh := fun _ γ _ γ' =>
  (γ'.arrs a).length = (γ.arrs a).length ∧
    ∀ k, 0 ≤ k → (k < lo ∨ hi < k) → cellOf γ' a k = cellOf γ a k

variable {a : GAVar} {lo hi lo' hi' : Int}

/-- Disjoint ranges: changing only `[lo, hi]` keeps `[lo', hi']`. -/
theorem onlyCells_le_keepCells (h : hi < lo' ∨ hi' < lo) :
    (onlyCells a lo hi : Act Gh) ≤ keepCells a lo' hi' :=
  fun _ _ _ _ ⟨hl, hc⟩ => ⟨hl, fun k h0 h1 h2 => hc k h0 (by omega)⟩

/-- Keeping a range keeps every range inside it. -/
theorem keepCells_mono (h₁ : lo ≤ lo') (h₂ : hi' ≤ hi) :
    (keepCells a lo hi : Act Gh) ≤ keepCells a lo' hi' :=
  fun _ _ _ _ ⟨hl, hc⟩ => ⟨hl, fun k h0 h1 h2 => hc k h0 (by omega) (by omega)⟩

/-- Changing only a range changes only the ranges around it. -/
theorem onlyCells_mono (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') :
    (onlyCells a lo hi : Act Gh) ≤ onlyCells a lo' hi' :=
  fun _ _ _ _ ⟨hl, hc⟩ => ⟨hl, fun k h0 h => hc k h0 (by omega)⟩

end Act

/-! ## Cells after a store -/

theorem cellOf_set_self {γ : GlobalState} {a : GAVar} {k v : Int}
    (hl : k.toNat < (γ.arrs a).length) :
    cellOf { γ with arrs := upd γ.arrs a ((γ.arrs a).set k.toNat v) } a k = v := by
  simp [cellOf, upd, hl]

theorem cellOf_set_ne {γ : GlobalState} {a : GAVar} {j k v : Int} (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hne : j ≠ k) :
    cellOf { γ with arrs := upd γ.arrs a ((γ.arrs a).set k.toNat v) } a j = cellOf γ a j := by
  have : k.toNat ≠ j.toNat := by omega
  simp [cellOf, upd, this]

theorem cellOf_set_other {γ : GlobalState} {a b : GAVar} {j : Int} {l : List Int} (h : b ≠ a) :
    cellOf { γ with arrs := upd γ.arrs a l } b j = cellOf γ b j := by
  simp [cellOf, upd, h]

theorem length_set_arr {γ : GlobalState} {a : GAVar} {k v : Int} :
    (({ γ with arrs := upd γ.arrs a ((γ.arrs a).set k.toNat v) } : GlobalState).arrs a).length =
      (γ.arrs a).length := by
  simp [upd]

/-- A store into `[lo, hi]` is an `onlyCells a lo hi` step. -/
theorem Guar.store_onlyCells {g : Gh} {σ : State} {a : GAVar} {lo hi k v : Int}
    (h0 : 0 ≤ k) (h₁ : lo ≤ k) (h₂ : k ≤ hi) :
    Guar (Act.onlyCells a lo hi) g σ g (σ.updArr a ((σ.glob.arrs a).set k.toNat v)) := by
  refine .of_gu ⟨length_set_arr, fun j hj h => ?_⟩
  exact cellOf_set_ne hj h0 (by omega)

end LHL.Conc.RG
