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
from 2026-09-26 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Common.Senv
import CompCert.Common.GlobalenvsProof

/-!
# Well-formed symbol environments

The Coq record `Senv.t` stores six proof fields alongside its five operations.
This port keeps the computational structure in `Senv.lean` and collects the
same six properties in the separate predicate `Senv.Wf` below.
-/

namespace CompCert
namespace Senv

/-- The six proof fields of CompCert's `Globalenvs.Senv.t`. -/
structure Wf (se : Senv) : Prop where
  findSymbolInjective :
    ∀ (id₁ id₂ : Ident) (b : Block),
      se.findSymbol id₁ = some b → se.findSymbol id₂ = some b → id₁ = id₂
  invertFindSymbol :
    ∀ (id : Ident) (b : Block),
      se.invertSymbol b = some id → se.findSymbol id = some b
  findInvertSymbol :
    ∀ (id : Ident) (b : Block),
      se.findSymbol id = some b → se.invertSymbol b = some id
  publicSymbolExists :
    ∀ (id : Ident), se.publicSymbol id = true → ∃ b, se.findSymbol id = some b
  findSymbolBelow :
    ∀ (id : Ident) (b : Block), se.findSymbol id = some b → b < se.nextBlock
  blockIsVolatileBelow :
    ∀ (b : Block), se.blockIsVolatile b = true → b < se.nextBlock

/-- A symbol lookup and its inverse agree in a well-formed environment. -/
theorem findSymbol_iff_invertSymbol (hwf : Wf se) (id : Ident) (b : Block) :
    se.findSymbol id = some b ↔ se.invertSymbol b = some id :=
  ⟨hwf.findInvertSymbol id b, hwf.invertFindSymbol id b⟩

/-- Two names cannot denote the same block. -/
theorem findSymbol_injective (hwf : Wf se)
    (id₁ id₂ : Ident) (b : Block)
    (f₁ : se.findSymbol id₁ = some b) (f₂ : se.findSymbol id₂ = some b) :
    id₁ = id₂ := by
  exact hwf.findSymbolInjective id₁ id₂ b f₁ f₂

/-- Every public symbol denotes a block below `nextBlock`. -/
theorem publicSymbol_below (hwf : Wf se) (id : Ident)
    (hpub : se.publicSymbol id = true) :
    ∃ b, se.findSymbol id = some b ∧ b < se.nextBlock := by
  obtain ⟨b, hfind⟩ := hwf.publicSymbolExists id hpub
  exact ⟨b, hfind, hwf.findSymbolBelow id b hfind⟩

end Senv

namespace Genv

/-- The range invariant for the definition table, analogous to `SymbRange`.
    It is needed because volatility is read from global-variable definitions. -/
def DefsRange (ge : Genv F V) : Prop :=
  ∀ (b : Block) (gd : Globdef F V), findDef ge b = some gd → b < ge.genvNext

theorem emptyGenv_defsRange (pub : List Ident) :
    DefsRange (emptyGenv pub : Genv F V) := by
  intro b gd h
  simp [findDef, emptyGenv, PTree.empty, PTree.get] at h

theorem addGlobal_defsRange (ge : Genv F V) (idg : Ident × Globdef F V)
    (hr : DefsRange ge) : DefsRange (addGlobal ge idg) := by
  intro b gd h
  simp only [findDef, addGlobal] at h
  have hpos := PTree.get_pos h
  by_cases he : b = ge.genvNext
  · subst he
    rw [PTree.get_set_same hpos] at h
    exact Nat.lt_succ_self _
  · rw [PTree.get_set_ne he] at h
    exact Nat.lt_succ_of_lt (hr b gd h)

theorem addGlobals_defsRange :
    ∀ (gl : List (Ident × Globdef F V)) (ge : Genv F V),
      DefsRange ge → DefsRange (addGlobals ge gl)
  | [], ge, hr => hr
  | idg :: gl, ge, hr => by
      exact addGlobals_defsRange gl (addGlobal ge idg) (addGlobal_defsRange ge idg hr)

theorem globalenv_defsRange (p : Program F V) : DefsRange (globalenv p) := by
  exact addGlobals_defsRange p.progDefs (emptyGenv p.progPublic)
    (emptyGenv_defsRange p.progPublic)

private theorem publicSymbol_exists (ge : Genv F V) (id : Ident) :
    publicSymbol ge id = true → ∃ b, findSymbol ge id = some b := by
  intro h
  simp only [publicSymbol] at h
  split at h
  · simp at h
  · rename_i b hfind
    exact ⟨b, hfind⟩

private theorem blockIsVolatile_below (ge : Genv F V) (hr : DefsRange ge)
    (b : Block) : blockIsVolatile ge b = true → b < ge.genvNext := by
  intro h
  simp only [blockIsVolatile] at h
  split at h
  · simp at h
  · rename_i gv hvar
    apply hr b (.Gvar gv)
    simp only [findVarInfo] at hvar
    split at hvar
    · rename_i gd hdef
      cases gd <;> simp_all
    · simp at hvar

/-- `Genv.toSenv` is well formed under exactly the three table invariants not
    derivable from the raw `Genv` data alone. -/
theorem toSenv_wf (ge : Genv F V) (hinj : SymbInj ge)
    (hsym : SymbRange ge) (hdefs : DefsRange ge) : Senv.Wf (toSenv ge) where
  findSymbolInjective := hinj
  invertFindSymbol := invert_find_symbol ge
  findInvertSymbol := find_invert_symbol ge hinj
  publicSymbolExists := publicSymbol_exists ge
  findSymbolBelow := hsym
  blockIsVolatileBelow := blockIsVolatile_below ge hdefs

/-- Every environment constructed by `Genv.globalenv` has a well-formed
    symbol view. -/
theorem globalenv_toSenv_wf (p : Program F V) : Senv.Wf (toSenv (globalenv p)) :=
  toSenv_wf (globalenv p) (globalenv_vars_inj p) (globalenv_symb_range p)
    (globalenv_defsRange p)

end Genv
end CompCert
