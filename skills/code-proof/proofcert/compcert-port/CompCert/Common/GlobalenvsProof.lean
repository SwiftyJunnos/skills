/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`common/Globalenvs.v` of CompCert 3.17.

Original notice of CompCert 3.17 `common/Globalenvs.v`, verbatim:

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
from 2026-09-01 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Lib.MapsProof
import CompCert.Common.Globalenvs

/-!
# Theory of `common/Globalenvs.v`'s `Genv`

`CompCert/Common/Globalenvs.lean` is kept definitions only; this file holds the
two facts about symbol tables that `cfrontend/Cexec.v`'s proofs need,
`Genv.invert_find_symbol` and `Genv.find_invert_symbol`.

The second one is where the port's "no proof fields" decision bites, and it is
worth spelling out.  Coq's `mkgenv` carries

```
genv_vars_inj: forall id1 id2 b,
  PTree.get id1 genv_symb = Some b -> PTree.get id2 genv_symb = Some b -> id1 = id2
```

as a *field*, so every `Genv.t` is injective by typing.  This port drops the
field, and the `Genv` structure therefore admits non-injective inhabitants, for
which `find_invert_symbol` is false.  But the property is not lost: it **holds
by construction**, because `addGlobal` allocates `genvNext` for each new symbol
and then increments it, so no block is ever reused.  So instead of carrying an
invariant we prove one, `globalenv_vars_inj`, and the theorems that used to get
`genv_vars_inj` for free take `SymbInj` as an explicit hypothesis.  That is
strictly stronger than CompCert's arrangement: a property of the construction,
not an invariant asserted of the type.

`globalenv_vars_inj` has no side condition, because `Maps.lean`'s `PTree`
treats the non-`positive` key `0` as absent; the earlier version of this file
needed `1 ≤ id` everywhere to work around `0` and `1` sharing the root slot.
-/

namespace CompCert
namespace Genv

variable {F V : Type}

/-! ## The two invariants -/

/-- `Globalenvs.v`'s `genv_vars_inj`, as a property of an environment rather
    than a field of the structure. -/
def SymbInj (ge : Genv F V) : Prop :=
  ∀ (id₁ id₂ : Ident) (b : Block),
    findSymbol ge id₁ = some b → findSymbol ge id₂ = some b → id₁ = id₂

/-- `Globalenvs.v`'s `genv_symb_range`.  Needed to strengthen the induction:
    injectivity alone is not preserved by `addGlobal` without knowing that the
    block it hands out is fresh. -/
def SymbRange (ge : Genv F V) : Prop :=
  ∀ (id : Ident) (b : Block), findSymbol ge id = some b → b < ge.genvNext

/-! ## The invariants hold of anything built by `globalenv` -/

theorem emptyGenv_range (pub : List Ident) : SymbRange (emptyGenv pub : Genv F V) := by
  intro id b h
  simp [findSymbol, emptyGenv, PTree.empty, PTree.get] at h

theorem emptyGenv_inj (pub : List Ident) : SymbInj (emptyGenv pub : Genv F V) := by
  intro id₁ id₂ b h _
  simp [findSymbol, emptyGenv, PTree.empty, PTree.get] at h

theorem addGlobal_range (ge : Genv F V) (idg : Ident × Globdef F V)
    (hr : SymbRange ge) : SymbRange (addGlobal ge idg) := by
  intro id b h
  simp only [findSymbol, addGlobal] at h
  have hpos := PTree.get_pos h
  by_cases he : id = idg.1
  · subst he
    rw [PTree.get_set_same hpos] at h
    cases h
    exact Nat.lt_succ_self _
  · rw [PTree.get_set_ne he] at h
    exact Nat.lt_succ_of_lt (hr id b h)

theorem addGlobal_inj (ge : Genv F V) (idg : Ident × Globdef F V)
    (hr : SymbRange ge) (hi : SymbInj ge) : SymbInj (addGlobal ge idg) := by
  intro id₁ id₂ b e1 e2
  simp only [findSymbol, addGlobal] at e1 e2
  have p1 := PTree.get_pos e1
  have p2 := PTree.get_pos e2
  by_cases c1 : id₁ = idg.1
  · by_cases c2 : id₂ = idg.1
    · rw [c1, c2]
    · subst c1
      rw [PTree.get_set_same p1] at e1
      rw [PTree.get_set_ne c2] at e2
      cases e1
      exact absurd (hr id₂ _ e2) (Nat.lt_irrefl _)
  · by_cases c2 : id₂ = idg.1
    · subst c2
      rw [PTree.get_set_same p2] at e2
      rw [PTree.get_set_ne c1] at e1
      cases e2
      exact absurd (hr id₁ _ e1) (Nat.lt_irrefl _)
    · rw [PTree.get_set_ne c1] at e1
      rw [PTree.get_set_ne c2] at e2
      exact hi id₁ id₂ b e1 e2

theorem addGlobals_inv : ∀ (gl : List (Ident × Globdef F V)) (ge : Genv F V),
    SymbRange ge → SymbInj ge →
    SymbRange (addGlobals ge gl) ∧ SymbInj (addGlobals ge gl)
  | [], ge, hr, hi => ⟨hr, hi⟩
  | idg :: gl, ge, hr, hi => by
      have := addGlobals_inv gl (addGlobal ge idg)
        (addGlobal_range ge idg hr) (addGlobal_inj ge idg hr hi)
      simpa [addGlobals, List.foldl] using this

/-- **The replacement for CompCert's `genv_vars_inj` field**: injectivity of the
    symbol table is a theorem about `globalenv`, not an invariant carried by the
    `Genv` type.  It holds because `addGlobal` hands out `genvNext` and then
    increments it, so no block is ever reused. -/
theorem globalenv_vars_inj (p : Program F V) : SymbInj (globalenv p) :=
  (addGlobals_inv p.progDefs (emptyGenv p.progPublic)
    (emptyGenv_range _) (emptyGenv_inj _)).2

theorem globalenv_symb_range (p : Program F V) : SymbRange (globalenv p) :=
  (addGlobals_inv p.progDefs (emptyGenv p.progPublic)
    (emptyGenv_range _) (emptyGenv_inj _)).1

/-! ## `invert_symbol` -/

/-- The step function `invert_symbol` folds with. -/
private def invStep (b : Block) (res : Option Ident) (id : Ident) (b' : Block) : Option Ident :=
  if b == b' then some id else res

private theorem invertSymbol_eq (ge : Genv F V) (b : Block) :
    invertSymbol ge b
      = (PTree.elements ge.genvSymb).foldl (fun acc kv => invStep b acc kv.1 kv.2) none := rfl

/-- Once the accumulator is `some`, it stays `some`. -/
private theorem foldl_some (b : Block) :
    ∀ (l : List (Positive × Block)) (x : Ident),
      ∃ y, l.foldl (fun acc kv => invStep b acc kv.1 kv.2) (some x) = some y
  | [], x => ⟨x, rfl⟩
  | (k, v) :: t, x => by
      simp only [List.foldl_cons, invStep]
      split
      · exact foldl_some b t k
      · exact foldl_some b t x

/-- Whatever the fold returns either came from the list or was already there. -/
private theorem foldl_inv (b : Block) :
    ∀ (l : List (Positive × Block)) (init : Option Ident) (id : Ident),
      l.foldl (fun acc kv => invStep b acc kv.1 kv.2) init = some id →
      (id, b) ∈ l ∨ init = some id
  | [], init, id, h => Or.inr h
  | (k, v) :: t, init, id, h => by
      simp only [List.foldl_cons, invStep] at h
      split at h
      · rename_i hbv
        simp only [beq_iff_eq] at hbv
        subst hbv
        rcases foldl_inv b t (some k) id h with hm | he
        · exact Or.inl (List.mem_cons_of_mem _ hm)
        · cases he; exact Or.inl (List.mem_cons_self)
      · rcases foldl_inv b t init id h with hm | he
        · exact Or.inl (List.mem_cons_of_mem _ hm)
        · exact Or.inr he

/-- If the pair is in the list, the fold cannot come back empty-handed. -/
private theorem foldl_complete (b : Block) :
    ∀ (l : List (Positive × Block)) (init : Option Ident) (id : Ident),
      (id, b) ∈ l → ∃ id', l.foldl (fun acc kv => invStep b acc kv.1 kv.2) init = some id'
  | [], init, id, h => absurd h (by simp)
  | (k, v) :: t, init, id, h => by
      simp only [List.foldl_cons, invStep]
      split
      · exact foldl_some b t k
      · rename_i hbv
        rcases List.mem_cons.mp h with he | hm
        · cases he; exact absurd (by simp) hbv
        · exact foldl_complete b t init id hm

/-- `Globalenvs.v`'s `Genv.invert_find_symbol`.  No injectivity needed. -/
theorem invert_find_symbol (ge : Genv F V) (id : Ident) (b : Block) :
    invertSymbol ge b = some id → findSymbol ge id = some b := by
  intro h
  rw [invertSymbol_eq] at h
  rcases foldl_inv b _ none id h with hm | he
  · exact PTree.elements_complete _ _ _ hm
  · exact absurd he (by simp)

/-- `Globalenvs.v`'s `Genv.find_invert_symbol`.  CompCert derives it from the
    `genv_vars_inj` field; here the injectivity is an explicit hypothesis,
    discharged for every `globalenv p` by `globalenv_vars_inj`. -/
theorem find_invert_symbol (ge : Genv F V) (hinj : SymbInj ge) (id : Ident) (b : Block) :
    findSymbol ge id = some b → invertSymbol ge b = some id := by
  intro h
  have hmem : (id, b) ∈ PTree.elements ge.genvSymb := PTree.elements_correct _ _ _ h
  obtain ⟨id', hfold⟩ := foldl_complete b (PTree.elements ge.genvSymb) none id hmem
  rw [invertSymbol_eq, hfold]
  rcases foldl_inv b _ none id' hfold with hm | he
  · have h1 : findSymbol ge id' = some b := PTree.elements_complete _ _ _ hm
    rw [hinj id' id b h1 h]
  · exact absurd he (by simp)

/-- `invert_symbol` only ever returns genuine `positive`s. -/
theorem invertSymbol_pos (ge : Genv F V) (id : Ident) (b : Block) :
    invertSymbol ge b = some id → 1 ≤ id := by
  intro h
  rw [invertSymbol_eq] at h
  rcases foldl_inv b _ none id h with hm | he
  · exact PTree.elements_keys_pos _ _ _ hm
  · exact absurd he (by simp)

end Genv

end CompCert
