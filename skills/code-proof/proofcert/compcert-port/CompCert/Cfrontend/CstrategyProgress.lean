/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Cstrategy.v` of CompCert 3.17.

Original notice of CompCert 3.17 `cfrontend/Cstrategy.v`, verbatim:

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
import CompCert.Cfrontend.Cstrategy

/-!
# Progress infrastructure for the CompCert C evaluation strategy

This module contains the syntax-directed predicates used by the decomposition
and progress argument of `Cstrategy.v`.  It is separate from `Cstrategy` so the
already established transition and simulation layer remains a stable build
dependency while the progress proof is developed.
-/

namespace CompCert
namespace Cstrategy

/-- All expressions in an argument list have reduced to values. -/
def ExprlistAllValues : Exprlist → Prop
  | .Enil => True
  | .Econs (.Eval _ _) rl => ExprlistAllValues rl
  | .Econs _ _ => False

theorem rvalList_allValues (vs : List Val) (rl : Exprlist) :
    ExprlistAllValues (RvalList vs rl) := by
  induction vs generalizing rl with
  | nil => simp [RvalList, ExprlistAllValues]
  | cons v vs ih =>
      cases rl with
      | Enil => simp [RvalList, ExprlistAllValues]
      | Econs r rl => simpa [RvalList, ExprlistAllValues] using ih rl

/-- The side-effecting expression forms selected once all earlier operands are
simple.  This is `Cstrategy.simple_side_effect`. -/
def SimpleSideEffect : Expr → Prop
  | .Evalof l _ => Simple l = true ∧ typeIsVolatile l.typeof = true
  | .Eseqand r1 _ _ | .Eseqor r1 _ _ | .Econdition r1 _ _ _ => Simple r1 = true
  | .Eassign l r _ | .Eassignop _ l r _ _ => Simple l = true ∧ Simple r = true
  | .Epostincr _ l _ => Simple l = true
  | .Ecomma r1 _ _ => Simple r1 = true
  | .Ecall rf args _ => Simple rf = true ∧ SimpleList args = true
  | .Ebuiltin _ _ args _ => SimpleList args = true
  | .Eparen r _ _ => Simple r = true
  | _ => False

/-- Result of the syntax-directed leftmost decomposition of an expression. -/
inductive ExprDecomposition (a : Expr) (target : Kind) : Prop where
  | simple : Simple a = true → ExprDecomposition a target
  | effect (C : Expr → Expr) (redex : Expr) :
      a = C redex → SimpleSideEffect redex → Leftcontext .RV target C →
      ExprDecomposition a target

/-- Result of decomposing an argument list. -/
inductive ExprlistDecomposition (rl : Exprlist) : Prop where
  | simple : SimpleList rl = true → ExprlistDecomposition rl
  | effect (C : Expr → Exprlist) (redex : Expr) :
      rl = C redex → SimpleSideEffect redex → Leftcontextlist .RV C →
      ExprlistDecomposition rl

/-- The top-level form of expression decomposition used by `canEstep`. -/
theorem decomposeTop_of_decompose
    {a : Expr} (h : ExprDecomposition a .RV) :
    Simple a = true ∨
      ∃ C redex, a = C redex ∧ SimpleSideEffect redex ∧ Leftcontext .RV .RV C := by
  cases h with
  | simple hs => exact .inl hs
  | effect C redex heq hside hctx => exact .inr ⟨C, redex, heq, hside, hctx⟩

/-! Constructor-local decomposition lemmas.  Keeping these small makes the
mutual expression/list induction below insensitive to dependent-index details. -/

theorem decomposeDeref {r : Expr} {ty : CType} :
    ExprDecomposition r .RV → ExprDecomposition (.Ederef r ty) .LV := by
  intro h
  cases h with
  | simple hs => exact .simple (by simpa [Simple] using hs)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Ederef (C x) ty) redex ?_ hside (.lctx_deref .RV C ty hctx)
      simp [heq]

theorem decomposeField {r : Expr} {field : Ident} {ty : CType} :
    ExprDecomposition r .RV → ExprDecomposition (.Efield r field ty) .LV := by
  intro h
  cases h with
  | simple hs => exact .simple (by simpa [Simple] using hs)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Efield (C x) field ty) redex ?_ hside
        (.lctx_field .RV C field ty hctx)
      simp [heq]

theorem decomposeUnop {op : UnaryOperation} {r : Expr} {ty : CType} :
    ExprDecomposition r .RV → ExprDecomposition (.Eunop op r ty) .RV := by
  intro h
  cases h with
  | simple hs => exact .simple (by simpa [Simple] using hs)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eunop op (C x) ty) redex ?_ hside
        (.lctx_unop .RV C op ty hctx)
      simp [heq]

theorem decomposeCast {r : Expr} {ty : CType} :
    ExprDecomposition r .RV → ExprDecomposition (.Ecast r ty) .RV := by
  intro h
  cases h with
  | simple hs => exact .simple (by simpa [Simple] using hs)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Ecast (C x) ty) redex ?_ hside
        (.lctx_cast .RV C ty hctx)
      simp [heq]

theorem decomposeAddrof {l : Expr} {ty : CType} :
    ExprDecomposition l .LV → ExprDecomposition (.Eaddrof l ty) .RV := by
  intro h
  cases h with
  | simple hs => exact .simple (by simpa [Simple] using hs)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eaddrof (C x) ty) redex ?_ hside
        (.lctx_addrof .RV C ty hctx)
      simp [heq]

theorem decomposeRvalofNonvolatile {l : Expr} {ty : CType}
    (hnv : typeIsVolatile l.typeof = false) :
    ExprDecomposition l .LV → ExprDecomposition (.Evalof l ty) .RV := by
  intro h
  cases h with
  | simple hs => exact .simple (by simp [Simple, hs, hnv])
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Evalof (C x) ty) redex ?_ hside
        (.lctx_rvalof .RV C ty hctx)
      simp [heq]

theorem decomposeRvalofVolatile {l : Expr} {ty : CType}
    (hs : Simple l = true) (hv : typeIsVolatile l.typeof = true) :
    ExprDecomposition (.Evalof l ty) .RV :=
  .effect (fun x => x) (.Evalof l ty) rfl ⟨hs, hv⟩ (.lctx_top .RV)

theorem decomposeBinop {op : BinaryOperation} {r1 r2 : Expr} {ty : CType}
    (h1 : ExprDecomposition r1 .RV) (h2 : ExprDecomposition r2 .RV) :
    ExprDecomposition (.Ebinop op r1 r2 ty) .RV := by
  cases h1 with
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Ebinop op (C x) r2 ty) redex ?_ hside
        (.lctx_binop_left .RV C op r2 ty hctx)
      simp [heq]
  | simple hs1 =>
      cases h2 with
      | simple hs2 => exact .simple (by simp [Simple, hs1, hs2])
      | effect C redex heq hside hctx =>
          refine .effect (fun x => .Ebinop op r1 (C x) ty) redex ?_ hside
            (.lctx_binop_right .RV C op r1 ty hs1 hctx)
          simp [heq]

theorem decomposeSeqand {r1 r2 : Expr} {ty : CType}
    (h1 : ExprDecomposition r1 .RV) : ExprDecomposition (.Eseqand r1 r2 ty) .RV := by
  cases h1 with
  | simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eseqand (C x) r2 ty) redex ?_ hside
        (.lctx_seqand .RV C r2 ty hctx)
      simp [heq]

theorem decomposeSeqor {r1 r2 : Expr} {ty : CType}
    (h1 : ExprDecomposition r1 .RV) : ExprDecomposition (.Eseqor r1 r2 ty) .RV := by
  cases h1 with
  | simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eseqor (C x) r2 ty) redex ?_ hside
        (.lctx_seqor .RV C r2 ty hctx)
      simp [heq]

theorem decomposeCondition {r1 r2 r3 : Expr} {ty : CType}
    (h1 : ExprDecomposition r1 .RV) : ExprDecomposition (.Econdition r1 r2 r3 ty) .RV := by
  cases h1 with
  | simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Econdition (C x) r2 r3 ty) redex ?_ hside
        (.lctx_condition .RV C r2 r3 ty hctx)
      simp [heq]

theorem decomposeComma {r1 r2 : Expr} {ty : CType}
    (h1 : ExprDecomposition r1 .RV) : ExprDecomposition (.Ecomma r1 r2 ty) .RV := by
  cases h1 with
  | simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Ecomma (C x) r2 ty) redex ?_ hside
        (.lctx_comma .RV C r2 ty hctx)
      simp [heq]

theorem decomposeAssign {l r : Expr} {ty : CType}
    (hl : ExprDecomposition l .LV) (hr : ExprDecomposition r .RV) :
    ExprDecomposition (.Eassign l r ty) .RV := by
  cases hl with
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eassign (C x) r ty) redex ?_ hside
        (.lctx_assign_left .RV C r ty hctx)
      simp [heq]
  | simple hsl =>
      cases hr with
      | simple hsr => exact .effect (fun x => x) _ rfl ⟨hsl, hsr⟩ (.lctx_top .RV)
      | effect C redex heq hside hctx =>
          refine .effect (fun x => .Eassign l (C x) ty) redex ?_ hside
            (.lctx_assign_right .RV C l ty hsl hctx)
          simp [heq]

theorem decomposeAssignop {op : BinaryOperation} {l r : Expr} {tyres ty : CType}
    (hl : ExprDecomposition l .LV) (hr : ExprDecomposition r .RV) :
    ExprDecomposition (.Eassignop op l r tyres ty) .RV := by
  cases hl with
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eassignop op (C x) r tyres ty) redex ?_ hside
        (.lctx_assignop_left .RV C op r tyres ty hctx)
      simp [heq]
  | simple hsl =>
      cases hr with
      | simple hsr => exact .effect (fun x => x) _ rfl ⟨hsl, hsr⟩ (.lctx_top .RV)
      | effect C redex heq hside hctx =>
          refine .effect (fun x => .Eassignop op l (C x) tyres ty) redex ?_ hside
            (.lctx_assignop_right .RV C op l tyres ty hsl hctx)
          simp [heq]

theorem decomposePostincr {id : IncrOrDecr} {l : Expr} {ty : CType}
    (hl : ExprDecomposition l .LV) : ExprDecomposition (.Epostincr id l ty) .RV := by
  cases hl with
  | simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Epostincr id (C x) ty) redex ?_ hside
        (.lctx_postincr .RV C id ty hctx)
      simp [heq]

theorem decomposeParen {r : Expr} {tycast ty : CType}
    (hr : ExprDecomposition r .RV) : ExprDecomposition (.Eparen r tycast ty) .RV := by
  cases hr with
  | simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C redex heq hside hctx =>
      refine .effect (fun x => .Eparen (C x) tycast ty) redex ?_ hside
        (.lctx_paren .RV C tycast ty hctx)
      simp [heq]

theorem decomposeListCons {r : Expr} {rl : Exprlist}
    (hr : ExprDecomposition r .RV) (ht : ExprlistDecomposition rl) :
    ExprlistDecomposition (.Econs r rl) := by
  cases hr with
  | effect C x heq hs hc =>
      refine .effect (fun y => .Econs (C y) rl) x ?_ hs (.lctx_list_head .RV C rl hc)
      simp [heq]
  | simple hsr =>
      cases ht with
      | simple hst => exact .simple (by simp [SimpleList, hsr, hst])
      | effect C x heq hs hc =>
          refine .effect (fun y => .Econs r (C y)) x ?_ hs (.lctx_list_tail .RV C r hsr hc)
          simp [heq]

theorem decomposeCall {rf : Expr} {args : Exprlist} {ty : CType}
    (hf : ExprDecomposition rf .RV) (ha : ExprlistDecomposition args) :
    ExprDecomposition (.Ecall rf args ty) .RV := by
  cases hf with
  | effect C x heq hs hc =>
      refine .effect (fun y => .Ecall (C y) args ty) x ?_ hs (.lctx_call_left .RV C args ty hc)
      simp [heq]
  | simple hsf =>
      cases ha with
      | simple hsa => exact .effect (fun x => x) _ rfl ⟨hsf, hsa⟩ (.lctx_top .RV)
      | effect C x heq hs hc =>
          refine .effect (fun y => .Ecall rf (C y) ty) x ?_ hs
            (.lctx_call_right .RV C rf ty hsf hc)
          simp [heq]

theorem decomposeBuiltin {ef : ExternalFunction} {tys : List CType}
    {args : Exprlist} {ty : CType} (ha : ExprlistDecomposition args) :
    ExprDecomposition (.Ebuiltin ef tys args ty) .RV := by
  cases ha with
  | simple hs => exact .effect (fun x => x) _ rfl hs (.lctx_top .RV)
  | effect C x heq hs hc =>
      refine .effect (fun y => .Ebuiltin ef tys (C y) ty) x ?_ hs
        (.lctx_builtin .RV C ef tys ty hc)
      simp [heq]

end Cstrategy
end CompCert
