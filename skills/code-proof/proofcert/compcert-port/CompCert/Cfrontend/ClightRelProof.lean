/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Clight.v` of CompCert 3.17.

Original notice of CompCert 3.17 `cfrontend/Clight.v`, verbatim:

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
import CompCert.Cfrontend.ClightRel

/-!
# Basic functionality properties of the relational Clight semantics

The relations in `ClightRel` are executable functions presented as inductive
judgements.  This file records the corresponding uniqueness properties used
by later simulation proofs.
-/

namespace CompCert
namespace ClightRel

open Clight

/-! ## Location accesses -/

theorem loadBitfield_deterministic {ty sz sg pos width m addr v₁ v₂}
    (h₁ : LoadBitfield ty sz sg pos width m addr v₁)
    (h₂ : LoadBitfield ty sz sg pos width m addr v₂) : v₁ = v₂ := by
  cases h₁
  cases h₂
  grind

theorem storeBitfield_deterministic {ty sz sg pos width m addr v m₁ r₁ m₂ r₂}
    (h₁ : StoreBitfield ty sz sg pos width m addr v m₁ r₁)
    (h₂ : StoreBitfield ty sz sg pos width m addr v m₂ r₂) :
    m₁ = m₂ ∧ r₁ = r₂ := by
  cases h₁
  cases h₂
  grind

theorem derefLoc_deterministic {ty m b ofs bf v₁ v₂}
    (h₁ : DerefLoc ty m b ofs bf v₁) (h₂ : DerefLoc ty m b ofs bf v₂) :
    v₁ = v₂ := by
  cases h₁ <;> cases h₂ <;> grind [loadBitfield_deterministic]

theorem assignLoc_deterministic {ce ty m b ofs bf v m₁ m₂}
    (h₁ : AssignLoc ce ty m b ofs bf v m₁)
    (h₂ : AssignLoc ce ty m b ofs bf v m₂) : m₁ = m₂ := by
  cases h₁ <;> cases h₂ <;> grind [storeBitfield_deterministic]

/-! ## Pure expression evaluation -/

private def isLvalue : Clight.Expr → Bool
  | .Evar .. | .Ederef .. | .Efield .. => true
  | _ => false

private theorem EvalLvalue.isLvalue {ge e le m a b ofs bf}
    (h : EvalLvalue ge e le m a b ofs bf) : isLvalue a = true := by
  cases h <;> rfl

private theorem evalLvalue_impossible {ge e le m a b ofs bf}
    (h : EvalLvalue ge e le m a b ofs bf) (ha : isLvalue a = false) : False := by
  have hv := h.isLvalue
  rw [ha] at hv
  contradiction

private theorem evalExpr_deterministic_aux {ge e le m a v₁}
    (h₁ : EvalExpr ge e le m a v₁) :
    ∀ (v₂ : Val), EvalExpr ge e le m a v₂ → v₁ = v₂ := by
  induction h₁ using EvalExpr.rec
    (motive_2 := fun a b₁ ofs₁ bf₁ _ =>
      ∀ (b₂ : Block) (ofs₂ : Ptrofs) (bf₂ : Bitfield),
        EvalLvalue ge e le m a b₂ ofs₂ bf₂ →
        b₁ = b₂ ∧ ofs₁ = ofs₂ ∧ bf₁ = bf₂) with
  | eval_Econst_int =>
      intro v₂ h₂
      cases h₂ with
      | eval_Econst_int => rfl
      | eval_Elvalue => rename_i _ _ _ hl _; exact (evalLvalue_impossible hl rfl).elim
  | eval_Econst_float =>
      intro v₂ h₂
      cases h₂ with
      | eval_Econst_float => rfl
      | eval_Elvalue => rename_i _ _ _ hl _; exact (evalLvalue_impossible hl rfl).elim
  | eval_Econst_single =>
      intro v₂ h₂
      cases h₂ with
      | eval_Econst_single => rfl
      | eval_Elvalue => rename_i _ _ _ hl _; exact (evalLvalue_impossible hl rfl).elim
  | eval_Econst_long =>
      intro v₂ h₂
      cases h₂ with
      | eval_Econst_long => rfl
      | eval_Elvalue => rename_i _ _ _ hl _; exact (evalLvalue_impossible hl rfl).elim
  | eval_Etempvar id ty v hget =>
      intro v₂ h₂
      cases h₂ with
      | eval_Etempvar id ty v' hget' => grind
      | eval_Elvalue => rename_i _ _ _ hl _; exact (evalLvalue_impossible hl rfl).elim
  | eval_Eaddrof a ty loc ofs hl ih =>
      intro v₂ h₂
      cases h₂ with
      | eval_Eaddrof a ty loc' ofs' hl' =>
          obtain ⟨rfl, rfl, _⟩ := ih loc' ofs' .Full hl'
          rfl
      | eval_Elvalue => rename_i _ _ _ hl' _; exact (evalLvalue_impossible hl' rfl).elim
  | eval_Eunop op a ty x v hx hop ih =>
      intro v₂ h₂
      cases h₂ with
      | eval_Eunop op a ty x' v' hx' hop' =>
          have : x = x' := ih x' hx'
          subst x'
          grind
      | eval_Elvalue => rename_i _ _ _ hl _; exact (evalLvalue_impossible hl rfl).elim
  | eval_Ebinop op a₁ a₂ ty x₁ x₂ v ha₁ ha₂ hop ih₁ ih₂ =>
      intro v₂ h₂
      cases h₂ with
      | eval_Ebinop op a₁ a₂ ty y₁ y₂ v' hb₁ hb₂ hop' =>
          have hxy₁ : x₁ = y₁ := ih₁ y₁ hb₁
          have hxy₂ : x₂ = y₂ := ih₂ y₂ hb₂
          subst y₁
          subst y₂
          grind
      | eval_Elvalue => rename_i _ _ _ hl _; exact (evalLvalue_impossible hl rfl).elim
  | eval_Ecast a ty x v hx hcast ih =>
      intro v₂ h₂
      cases h₂ with
      | eval_Ecast a ty x' v' hx' hcast' =>
          have : x = x' := ih x' hx'
          subst x'
          grind
      | eval_Elvalue => rename_i _ _ _ hl _; exact (evalLvalue_impossible hl rfl).elim
  | eval_Esizeof =>
      intro v₂ h₂
      cases h₂ with
      | eval_Esizeof => rfl
      | eval_Elvalue => rename_i _ _ _ hl _; exact (evalLvalue_impossible hl rfl).elim
  | eval_Ealignof =>
      intro v₂ h₂
      cases h₂ with
      | eval_Ealignof => rfl
      | eval_Elvalue => rename_i _ _ _ hl _; exact (evalLvalue_impossible hl rfl).elim
  | eval_Elvalue a loc ofs bf v hl hd ih =>
      intro v₂ h₂
      cases h₂ with
      | eval_Econst_int | eval_Econst_float | eval_Econst_single | eval_Econst_long
      | eval_Etempvar | eval_Eaddrof | eval_Eunop | eval_Ebinop | eval_Ecast
      | eval_Esizeof | eval_Ealignof =>
          exact (evalLvalue_impossible hl rfl).elim
      | eval_Elvalue a loc' ofs' bf' v' hl' hd' =>
          obtain ⟨rfl, rfl, rfl⟩ := ih loc' ofs' bf' hl'
          exact derefLoc_deterministic hd hd'
  | eval_Evar_local id l ty hget =>
      cases ‹EvalLvalue ge e le m _ _ _ _› with
      | eval_Evar_local id l' ty hget' => grind
      | eval_Evar_global id l' ty hnone _ => grind
  | eval_Evar_global id l ty hnone hfind =>
      cases ‹EvalLvalue ge e le m _ _ _ _› with
      | eval_Evar_local id l' ty hget' => grind
      | eval_Evar_global id l' ty hnone' hfind' => grind
  | eval_Ederef a ty l ofs ha ih =>
      cases ‹EvalLvalue ge e le m _ _ _ _› with
      | eval_Ederef a ty l' ofs' ha' =>
          have hp := ih _ ha'
          grind
  | eval_Efield_struct a i ty l ofs id co att delta bf ha hty hco hoff ih =>
      cases ‹EvalLvalue ge e le m _ _ _ _› with
      | eval_Efield_struct a i ty l' ofs' id' co' att' delta' bf' ha' hty' hco' hoff' =>
          have hp := ih _ ha'
          grind
      | eval_Efield_union a i ty l' ofs' id' co' att' delta' bf' ha' hty' hco' hoff' =>
          have hp := ih _ ha'
          grind
  | eval_Efield_union a i ty l ofs id co att delta bf ha hty hco hoff ih =>
      cases ‹EvalLvalue ge e le m _ _ _ _› with
      | eval_Efield_struct a i ty l' ofs' id' co' att' delta' bf' ha' hty' hco' hoff' =>
          have hp := ih _ ha'
          grind
      | eval_Efield_union a i ty l' ofs' id' co' att' delta' bf' ha' hty' hco' hoff' =>
          have hp := ih _ ha'
          grind

theorem evalExpr_deterministic {ge e le m a v₁ v₂}
    (h₁ : EvalExpr ge e le m a v₁) (h₂ : EvalExpr ge e le m a v₂) :
    v₁ = v₂ :=
  evalExpr_deterministic_aux h₁ v₂ h₂

theorem evalLvalue_deterministic {ge e le m a b₁ ofs₁ bf₁ b₂ ofs₂ bf₂}
    (h₁ : EvalLvalue ge e le m a b₁ ofs₁ bf₁)
    (h₂ : EvalLvalue ge e le m a b₂ ofs₂ bf₂) :
    b₁ = b₂ ∧ ofs₁ = ofs₂ ∧ bf₁ = bf₂ := by
  cases h₁ <;> cases h₂ <;> grind [evalExpr_deterministic]

theorem evalExprlist_deterministic {ge e le m al tyl vl₁ vl₂}
    (h₁ : EvalExprlist ge e le m al tyl vl₁)
    (h₂ : EvalExprlist ge e le m al tyl vl₂) : vl₁ = vl₂ := by
  induction h₁ generalizing vl₂ with
  | eval_Enil => cases h₂; rfl
  | eval_Econs a al ty tyl v₁ v₁' vl₁ ha₁ hc₁ hl₁ ih =>
      cases h₂ with
      | eval_Econs _ _ _ _ v₂ v₂' vl₂ ha₂ hc₂ hl₂ =>
          have hv : v₁ = v₂ := evalExpr_deterministic ha₁ ha₂
          subst v₂
          have hv' : v₁' = v₂' := by grind
          subst v₂'
          rw [ih hl₂]

/-! ## Function-local storage -/

theorem allocVariables_deterministic {ge e m vars e₁ m₁ e₂ m₂}
    (h₁ : AllocVariables ge e m vars e₁ m₁)
    (h₂ : AllocVariables ge e m vars e₂ m₂) : e₁ = e₂ ∧ m₁ = m₂ := by
  induction h₁ with
  | alloc_variables_nil =>
      cases h₂
      exact ⟨rfl, rfl⟩
  | alloc_variables_cons e m id ty vars ma ba mb eb halloc htail ih =>
      cases h₂ with
      | alloc_variables_cons _ _ _ _ _ ma' ba' mb' eb' halloc' htail' =>
          have hpair : (ma, ba) = (ma', ba') := by grind
          cases hpair
          exact ih htail'

theorem bindParameters_deterministic {ge e m params args m₁ m₂}
    (h₁ : BindParameters ge e m params args m₁)
    (h₂ : BindParameters ge e m params args m₂) : m₁ = m₂ := by
  induction h₁ with
  | bind_parameters_nil =>
      cases h₂
      rfl
  | bind_parameters_cons m id ty params v vl b ma mb hget hassign htail ih =>
      cases h₂ with
      | bind_parameters_cons _ _ _ _ _ _ b' ma' mb' hget' hassign' htail' =>
          have hb : b = b' := by grind
          subst b'
          have hm : ma = ma' := assignLoc_deterministic hassign hassign'
          subst ma'
          exact ih htail'

end ClightRel
end CompCert
