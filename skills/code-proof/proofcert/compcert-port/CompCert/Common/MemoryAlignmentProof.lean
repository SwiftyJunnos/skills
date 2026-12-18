/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Memory.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Memory.v`, verbatim:

(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*          Sandrine Blazy, ENSIIE and INRIA Paris-Rocquencourt        *)
(*          with contributions from Andrew Appel, Rob Dockins,         *)
(*          and Gordon Stewart (Princeton University)                  *)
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
import CompCert.Common.MemoryWf

/-! Alignment and non-overlap facts used by block-copy injection. -/

namespace CompCert
namespace Mem

private theorem perm_nonempty_of {m : Mem} {b : Block} {ofs : Int}
    {k : PermKind} {p : Permission} (hp : Mem.perm m b ofs k p = true) :
    Mem.perm m b ofs k .Nonempty = true := by
  unfold Mem.perm permOrder' Permission.order Permission.rank at hp ⊢
  cases hacc : PMap.get b m.memAccess ofs k with
  | none => simp [hacc] at hp
  | some q => cases q <;> cases p <;> simp_all

theorem rangePermNonemptyOf {m : Mem} {b : Block} {lo hi : Int}
    {k : PermKind} {p : Permission}
    (hr : Mem.rangePerm m b lo hi k p = true) :
    Mem.rangePerm m b lo hi k .Nonempty = true := by
  rw [Mem.rangePerm] at hr ⊢
  split at hr
  · rename_i hlt
    split
    · simp only [Bool.and_eq_true] at hr ⊢
      exact ⟨perm_nonempty_of hr.1, rangePermNonemptyOf hr.2⟩
    · rename_i hn; omega
  · rename_i hn
    split
    · rename_i hlt; omega
    · rfl
termination_by (hi - lo).toNat
decreasing_by omega

private theorem rangePerm_at {m : Mem} {b : Block} {lo hi i : Int}
    {k : PermKind} {p : Permission}
    (hr : Mem.rangePerm m b lo hi k p = true) (hlo : lo ≤ i) (hhi : i < hi) :
    Mem.perm m b i k p = true := by
  rw [Mem.rangePerm] at hr
  split at hr
  · simp only [Bool.and_eq_true] at hr
    by_cases heq : i = lo
    · subst i; exact hr.1
    · exact rangePerm_at hr.2 (by omega) hhi
  · rename_i hn; omega
termination_by (hi - lo).toNat
decreasing_by omega

private theorem rangePerm_prefix {m : Mem} {b : Block} {lo mid hi : Int}
    {k : PermKind} {p : Permission}
    (hr : Mem.rangePerm m b lo hi k p = true) (hm : mid ≤ hi) :
    Mem.rangePerm m b lo mid k p = true := by
  rw [Mem.rangePerm]
  split
  · rename_i hlt
    simp only [Bool.and_eq_true]
    have htail : Mem.rangePerm m b (lo + 1) hi k p = true := by
      have hr' := hr
      rw [Mem.rangePerm] at hr'
      split at hr'
      · simp only [Bool.and_eq_true] at hr'
        exact hr'.2
      · rename_i hn; omega
    exact ⟨rangePerm_at hr (by omega) (by omega),
      rangePerm_prefix (lo := lo + 1) (mid := mid) (hi := hi) htail (by omega)⟩
  · rfl
termination_by (mid - lo).toNat
decreasing_by omega

theorem alignedAreaInject {f : MemInj} {m tm : Mem}
    (hwf : Mem.Wf m) {b tb : Block} {ofs al sz delta : Int}
    (hinj : Mem.Inject f m tm)
    (hal : al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8) (hsz : 0 < sz)
    (halSz : zdivides al sz = true)
    (hr : Mem.rangePerm m b ofs (ofs + sz) .Cur .Nonempty = true)
    (halOfs : zdivides al ofs = true) (hmap : f b = some (tb, delta)) :
    zdivides al (ofs + delta) = true := by
  rcases hal with rfl | rfl | rfl | rfl
  · simp [zdivides, zmod, Int.fmod_eq_emod]
  · have hsz2 : 2 ≤ sz := by
      simp [zdivides, zmod, Int.fmod_eq_emod] at halSz
      omega
    have hr' := rangePerm_prefix hr (show ofs + 2 ≤ ofs + sz by omega)
    have hmax := hwf.cur_range_implies_max hr'
    have hva : Mem.validAccess m .Mint16unsigned b ofs .Nonempty = true := by
      simp only [Mem.validAccess, MemoryChunk.size, MemoryChunk.align, Bool.and_eq_true]
      exact ⟨hr', halOfs⟩
    have ht := Mem.validAccess_inject hinj hmap hmax hva
    have htparts : Mem.rangePerm tm tb (ofs + delta) (ofs + delta + 2)
          .Cur .Nonempty = true ∧ zdivides 2 (ofs + delta) = true := by
      simpa only [Mem.validAccess, MemoryChunk.size, MemoryChunk.align,
        Bool.and_eq_true] using ht
    exact htparts.2
  · have hsz4 : 4 ≤ sz := by
      simp [zdivides, zmod, Int.fmod_eq_emod] at halSz
      omega
    have hr' := rangePerm_prefix hr (show ofs + 4 ≤ ofs + sz by omega)
    have hmax := hwf.cur_range_implies_max hr'
    have hva : Mem.validAccess m .Mint32 b ofs .Nonempty = true := by
      simp only [Mem.validAccess, MemoryChunk.size, MemoryChunk.align, Bool.and_eq_true]
      exact ⟨hr', halOfs⟩
    have ht := Mem.validAccess_inject hinj hmap hmax hva
    have htparts : Mem.rangePerm tm tb (ofs + delta) (ofs + delta + 4)
          .Cur .Nonempty = true ∧ zdivides 4 (ofs + delta) = true := by
      simpa only [Mem.validAccess, MemoryChunk.size, MemoryChunk.align,
        Bool.and_eq_true] using ht
    exact htparts.2
  · have hsz8 : 8 ≤ sz := by
      simp [zdivides, zmod, Int.fmod_eq_emod] at halSz
      omega
    have hr' := rangePerm_prefix hr (show ofs + 8 ≤ ofs + sz by omega)
    have hmax := hwf.cur_range_implies_max hr'
    have hva : Mem.validAccess m .Mint64 b ofs .Nonempty = true := by
      simp only [Mem.validAccess, MemoryChunk.size, MemoryChunk.align, Bool.and_eq_true]
      exact ⟨hr', halOfs⟩
    have ht := Mem.validAccess_inject hinj hmap hmax hva
    have htparts : Mem.rangePerm tm tb (ofs + delta) (ofs + delta + 8)
          .Cur .Nonempty = true ∧ zdivides 8 (ofs + delta) = true := by
      simpa only [Mem.validAccess, MemoryChunk.size, MemoryChunk.align,
        Bool.and_eq_true] using ht
    exact htparts.2

theorem disjointOrEqualInject {f : MemInj} {m tm : Mem}
    {b₁ tb₁ b₂ tb₂ : Block} {delta₁ delta₂ ofs₁ ofs₂ sz : Int}
    (hinj : Mem.Inject f m tm)
    (hmap₁ : f b₁ = some (tb₁, delta₁))
    (hmap₂ : f b₂ = some (tb₂, delta₂))
    (hr₁ : Mem.rangePerm m b₁ ofs₁ (ofs₁ + sz) .Max .Nonempty = true)
    (hr₂ : Mem.rangePerm m b₂ ofs₂ (ofs₂ + sz) .Max .Nonempty = true)
    (hsz : 0 < sz)
    (hdisj : b₁ ≠ b₂ ∨ ofs₁ = ofs₂ ∨ ofs₁ + sz ≤ ofs₂ ∨ ofs₂ + sz ≤ ofs₁) :
    tb₁ ≠ tb₂ ∨ ofs₁ + delta₁ = ofs₂ + delta₂ ∨
      ofs₁ + delta₁ + sz ≤ ofs₂ + delta₂ ∨
      ofs₂ + delta₂ + sz ≤ ofs₁ + delta₁ := by
  by_cases hb : b₁ = b₂
  · subst b₂
    rw [hmap₁] at hmap₂
    have hp : (tb₁, delta₁) = (tb₂, delta₂) := Option.some.inj hmap₂
    have htb : tb₁ = tb₂ := congrArg Prod.fst hp
    have hd : delta₁ = delta₂ := congrArg Prod.snd hp
    subst tb₂
    subst delta₂
    rcases hdisj with hne | heq | hleft | hright
    · exact (hne rfl).elim
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · by_cases htb : tb₁ = tb₂
    · subst tb₂
      right; right
      by_cases hleft : ofs₁ + delta₁ + sz ≤ ofs₂ + delta₂
      · exact Or.inl hleft
      · right
        apply Classical.byContradiction
        intro hright
        have hright' : ¬ ofs₂ + delta₂ + sz ≤ ofs₁ + delta₁ := by
          simpa using hright
        by_cases hstart : ofs₁ + delta₁ ≤ ofs₂ + delta₂
        · let i₁ := ofs₂ + delta₂ - delta₁
          have hp₁ := rangePerm_at hr₁ (i := i₁) (by dsimp [i₁]; omega)
            (by dsimp [i₁]; omega)
          have hp₂ := rangePerm_at hr₂ (i := ofs₂) (by omega) (by omega)
          have hno := hinj.noOverlap b₁ tb₁ delta₁ b₂ tb₁ delta₂ i₁ ofs₂
            hb hmap₁ hmap₂ hp₁ hp₂
          rcases hno with hbad | hbad
          · exact hbad rfl
          · exact hbad (by dsimp [i₁]; omega)
        · let i₂ := ofs₁ + delta₁ - delta₂
          have hp₁ := rangePerm_at hr₁ (i := ofs₁) (by omega) (by omega)
          have hp₂ := rangePerm_at hr₂ (i := i₂) (by dsimp [i₂]; omega)
            (by dsimp [i₂]; omega)
          have hno := hinj.noOverlap b₁ tb₁ delta₁ b₂ tb₁ delta₂ ofs₁ i₂
            hb hmap₁ hmap₂ hp₁ hp₂
          rcases hno with hbad | hbad
          · exact hbad rfl
          · exact hbad (by dsimp [i₂]; omega)
    · exact Or.inl htb

end Mem
end CompCert
