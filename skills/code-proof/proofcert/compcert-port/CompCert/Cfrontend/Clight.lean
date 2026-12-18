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
from 2026-09-01 to 2026-10-23 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.Csyntax

/-!
# Port of `cfrontend/Clight.v` (abstract syntax only)

Clight is the language CompCert C is compiled into by `SimplExpr`: all
expressions are pure, and assignment, function call and builtin invocation are
statements rather than expressions.  Expressions may additionally mention
*temporaries*, a class of local variables that do not live in memory and whose
address cannot be taken.

Only the abstract syntax and the pure helpers around it are ported.  `Clight.v`
also defines a small-step semantics, but that one is relational (`Inductive
step`), not executable, so it is out of scope here: the executable semantics
this project ports is `Cexec.v`, on CompCert C.
-/

namespace CompCert
namespace Clight

/-- CompCert's `Clight.expr`.  The "pure" subset of C expressions: no string
    literals, no assignment operators, plus `Etempvar`. -/
inductive Expr where
  | Econst_int (n : I32) (ty : CType)
  | Econst_float (n : CFloat) (ty : CType)
  | Econst_single (n : CFloat32) (ty : CType)
  | Econst_long (n : I64) (ty : CType)
  | Evar (x : Ident) (ty : CType)
  | Etempvar (x : Ident) (ty : CType)
  | Ederef (r : Expr) (ty : CType)
  | Eaddrof (l : Expr) (ty : CType)
  | Eunop (op : UnaryOperation) (r : Expr) (ty : CType)
  | Ebinop (op : BinaryOperation) (r1 r2 : Expr) (ty : CType)
  | Ecast (r : Expr) (ty : CType)
  | Efield (l : Expr) (f : Ident) (ty : CType)
  | Esizeof (ty' : CType) (ty : CType)
  | Ealignof (ty' : CType) (ty : CType)
  deriving Inhabited

namespace Expr

/-- CompCert's `Clight.typeof`. -/
def typeof : Expr → CType
  | Econst_int _ ty | Econst_float _ ty | Econst_single _ ty | Econst_long _ ty
  | Evar _ ty | Etempvar _ ty | Ederef _ ty | Eaddrof _ ty | Eunop _ _ ty
  | Ebinop _ _ _ ty | Ecast _ ty | Efield _ _ ty | Esizeof _ ty
  | Ealignof _ ty => ty

end Expr

/-! ## Statements -/

abbrev Label := Ident

mutual

/-- CompCert's `Clight.statement`.  The three C loops are replaced by the
    single infinite loop `Sloop s1 s2`, which runs `s1` then `s2` repeatedly;
    a `continue` in `s1` branches to `s2`. -/
inductive Statement where
  | Sskip
  | Sassign (l r : Expr)
  | Sset (id : Ident) (r : Expr)
  | Scall (optid : Option Ident) (f : Expr) (args : List Expr)
  | Sbuiltin (optid : Option Ident) (ef : ExternalFunction) (tyargs : List CType)
      (args : List Expr)
  | Ssequence (s1 s2 : Statement)
  | Sifthenelse (r : Expr) (s1 s2 : Statement)
  | Sloop (s1 s2 : Statement)
  | Sbreak
  | Scontinue
  | Sreturn (r : Option Expr)
  | Sswitch (r : Expr) (ls : LabeledStatements)
  | Slabel (l : Label) (s : Statement)
  | Sgoto (l : Label)

/-- CompCert's `Clight.labeled_statements`.  `none` is `default`, `some x` is
    `case x`. -/
inductive LabeledStatements where
  | LSnil
  | LScons (c : Option Int) (s : Statement) (ls : LabeledStatements)

end

instance : Inhabited Statement := ⟨.Sskip⟩
instance : Inhabited LabeledStatements := ⟨.LSnil⟩

/-! ### The derived loop forms -/

/-- CompCert's `Clight.Swhile`. -/
def Swhile (e : Expr) (s : Statement) : Statement :=
  .Sloop (.Ssequence (.Sifthenelse e .Sskip .Sbreak) s) .Sskip

/-- CompCert's `Clight.Sdowhile`. -/
def Sdowhile (s : Statement) (e : Expr) : Statement :=
  .Sloop s (.Sifthenelse e .Sskip .Sbreak)

/-- CompCert's `Clight.Sfor`. -/
def Sfor (s1 : Statement) (e2 : Expr) (s3 s4 : Statement) : Statement :=
  .Ssequence s1 (.Sloop (.Ssequence (.Sifthenelse e2 .Sskip .Sbreak) s3) s4)

/-! ## Functions and programs -/

/-- CompCert's `Clight.function`.  The extra field over `Csyntax.function` is
    `fnTemps`, the temporaries `SimplExpr` and `SimplLocals` introduce. -/
structure Function where
  fnReturn : CType
  fnCallconv : CallingConvention
  fnParams : List (Ident × CType)
  fnVars : List (Ident × CType)
  fnTemps : List (Ident × CType)
  fnBody : Statement
  deriving Inhabited

/-- CompCert's `Clight.var_names`. -/
def varNames (vars : List (Ident × CType)) : List Ident := vars.map Prod.fst

/-- CompCert's `Clight.fundef`, i.e. `Ctypes.fundef function`. -/
abbrev Fundef := CFundef Function

/-- CompCert's `Clight.type_of_function`. -/
def typeOfFunction (f : Function) : CType :=
  .Tfunction (typeOfParams f.fnParams) f.fnReturn f.fnCallconv

/-- CompCert's `Clight.type_of_fundef`. -/
def typeOfFundef : Fundef → CType
  | .Internal fd => typeOfFunction fd
  | .External _ args res cc => .Tfunction args res cc

/-- CompCert's `Clight.program`, i.e. `Ctypes.program function`. -/
abbrev Program := CProgram Function

end Clight
end CompCert
