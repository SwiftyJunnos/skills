/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Csyntax.v` of CompCert 3.17.

Original notice of CompCert 3.17 `cfrontend/Csyntax.v`, verbatim:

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
from 2026-08-31 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.Cop

/-!
# Port of `cfrontend/Csyntax.v`

The abstract syntax of CompCert C.  Expressions carry their type and may have
side effects anywhere, which is what makes the evaluation order unspecified and
`Cexec.step_expr` return a *list* of possible reductions.

Three of the expression forms never appear in source programs; they show up
during reduction: `Eval v` for pointers and `Vundef`, `Eloc`, and `Eparen`.
-/

namespace CompCert

mutual

/-- CompCert's `expr`. -/
inductive Expr where
  | Eval (v : Val) (ty : CType)
  | Evar (x : Ident) (ty : CType)
  | Efield (l : Expr) (f : Ident) (ty : CType)
  | Evalof (l : Expr) (ty : CType)
  | Ederef (r : Expr) (ty : CType)
  | Eaddrof (l : Expr) (ty : CType)
  | Eunop (op : UnaryOperation) (r : Expr) (ty : CType)
  | Ebinop (op : BinaryOperation) (r1 r2 : Expr) (ty : CType)
  | Ecast (r : Expr) (ty : CType)
  | Eseqand (r1 r2 : Expr) (ty : CType)
  | Eseqor (r1 r2 : Expr) (ty : CType)
  | Econdition (r1 r2 r3 : Expr) (ty : CType)
  | Esizeof (ty' : CType) (ty : CType)
  | Ealignof (ty' : CType) (ty : CType)
  | Eassign (l r : Expr) (ty : CType)
  | Eassignop (op : BinaryOperation) (l r : Expr) (tyres ty : CType)
  | Epostincr (id : IncrOrDecr) (l : Expr) (ty : CType)
  | Ecomma (r1 r2 : Expr) (ty : CType)
  | Ecall (r1 : Expr) (rargs : Exprlist) (ty : CType)
  | Ebuiltin (ef : ExternalFunction) (tyargs : List CType) (rargs : Exprlist) (ty : CType)
  | Eloc (b : Block) (ofs : Ptrofs) (bf : Bitfield) (ty : CType)
  | Eparen (r : Expr) (tycast : CType) (ty : CType)

/-- CompCert's `exprlist`. -/
inductive Exprlist where
  | Enil
  | Econs (r1 : Expr) (rl : Exprlist)

end

instance : Inhabited Expr := ⟨.Eval .Vundef .Tvoid⟩
instance : Inhabited Exprlist := ⟨.Enil⟩

namespace Expr

/-- Array access `r1[r2]` is the derived form `*(r1 + r2)`. -/
def Eindex (r1 r2 : Expr) (ty : CType) : Expr :=
  .Ederef (.Ebinop .Oadd r1 r2 (.Tpointer ty noattr)) ty

/-- Pre-increment / pre-decrement are `l += 1` / `l -= 1`. -/
def Epreincr (id : IncrOrDecr) (l : Expr) (ty : CType) : Expr :=
  .Eassignop (match id with | .Incr => .Oadd | .Decr => .Osub)
             l (.Eval (.Vint 1) typeInt32s) (typeconv ty) ty

/-- CompCert's `Eselection`: a conditional that evaluates both arms, expressed
    as a call to the `__builtin_sel` builtin. -/
def Eselection (r1 r2 r3 : Expr) (ty : CType) : Expr :=
  let t := XType.ofTyp (typOfType ty)
  let sg := Signature.mk' [.Xint, t, t] t
  .Ebuiltin (.EF_builtin "__builtin_sel" sg)
            [typeBool, ty, ty]
            (.Econs r1 (.Econs r2 (.Econs r3 .Enil)))
            ty

/-- CompCert's `typeof`. -/
def typeof : Expr → CType
  | Eloc _ _ _ ty | Evar _ ty | Ederef _ ty | Efield _ _ ty | Eval _ ty
  | Evalof _ ty | Eaddrof _ ty | Eunop _ _ ty | Ebinop _ _ _ ty | Ecast _ ty
  | Econdition _ _ _ ty | Eseqand _ _ ty | Eseqor _ _ ty | Esizeof _ ty
  | Ealignof _ ty | Eassign _ _ ty | Eassignop _ _ _ _ ty | Epostincr _ _ ty
  | Ecomma _ _ ty | Ecall _ _ ty | Ebuiltin _ _ _ ty | Eparen _ _ ty => ty

end Expr

/-! ## Statements -/

abbrev Label := Ident

mutual

/-- CompCert's `statement`. -/
inductive Statement where
  | Sskip
  | Sdo (r : Expr)
  | Ssequence (s1 s2 : Statement)
  | Sifthenelse (r : Expr) (s1 s2 : Statement)
  | Swhile (r : Expr) (s : Statement)
  | Sdowhile (r : Expr) (s : Statement)
  | Sfor (s1 : Statement) (r : Expr) (s2 s3 : Statement)
  | Sbreak
  | Scontinue
  | Sreturn (r : Option Expr)
  | Sswitch (r : Expr) (ls : LabeledStatements)
  | Slabel (l : Label) (s : Statement)
  | Sgoto (l : Label)

/-- CompCert's `labeled_statements`.  `none` is `default`, `some x` is `case x`. -/
inductive LabeledStatements where
  | LSnil
  | LScons (c : Option Int) (s : Statement) (ls : LabeledStatements)

end

instance : Inhabited Statement := ⟨.Sskip⟩
instance : Inhabited LabeledStatements := ⟨.LSnil⟩

/-! ## Functions and programs -/

/-- CompCert's `Csyntax.function`. -/
structure Function where
  fnReturn : CType
  fnCallconv : CallingConvention
  fnParams : List (Ident × CType)
  fnVars : List (Ident × CType)
  fnBody : Statement
  deriving Inhabited

def varNames (vars : List (Ident × CType)) : List Ident := vars.map Prod.fst

/-- CompCert's `Csyntax.fundef`. -/
abbrev CFundefC := CFundef Function

def typeOfFunction (f : Function) : CType :=
  .Tfunction (typeOfParams f.fnParams) f.fnReturn f.fnCallconv

def typeOfFundef : CFundefC → CType
  | .Internal fd => typeOfFunction fd
  | .External _ args res cc => .Tfunction args res cc

/-- CompCert's `Csyntax.program`. -/
abbrev CsyntaxProgram := CProgram Function

end CompCert
