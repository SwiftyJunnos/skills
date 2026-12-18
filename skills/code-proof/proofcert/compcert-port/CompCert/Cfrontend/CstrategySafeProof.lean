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

namespace CompCert
namespace Cstrategy

theorem EvalSimpleRvalue.safe {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} {a : Expr} {v : Val}
    (h : EvalSimpleRvalue ge e m a v) (C : Expr → Expr)
    (hC : Context .RV .RV C) (hs : Safe S ge (.ExprState f (C a) k e m)) :
    Safe S ge (.ExprState f (C (.Eval v a.typeof)) k e m) :=
  safe_steps hs (h.steps C hC)

theorem EvalSimpleLvalue.safe {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} {a : Expr} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} (h : EvalSimpleLvalue ge e m a b ofs bf) (C : Expr → Expr)
    (hC : Context .LV .RV C) (hs : Safe S ge (.ExprState f (C a) k e m)) :
    Safe S ge (.ExprState f (C (.Eloc b ofs bf a.typeof)) k e m) :=
  safe_steps hs (h.steps C hC)

/-! Base cases of `simple_can_eval`. -/

theorem simpleCanEval_val (ge : CGenv) (e : CEnv) (m : Mem) (v : Val) (ty : CType) :
    ∃ v', EvalSimpleRvalue ge e m (.Eval v ty) v' :=
  ⟨v, .esr_val v ty⟩

theorem simpleCanEval_sizeof (ge : CGenv) (e : CEnv) (m : Mem) (ty1 ty : CType) :
    ∃ v, EvalSimpleRvalue ge e m (.Esizeof ty1 ty) v :=
  ⟨.Vptrofs (Ptrofs.repr (sizeof ge.genvCenv ty1)), .esr_sizeof ty1 ty⟩

theorem simpleCanEval_alignof (ge : CGenv) (e : CEnv) (m : Mem) (ty1 ty : CType) :
    ∃ v, EvalSimpleRvalue ge e m (.Ealignof ty1 ty) v :=
  ⟨.Vptrofs (Ptrofs.repr (alignof ge.genvCenv ty1)), .esr_alignof ty1 ty⟩

theorem simpleCanEval_var_local {ge : CGenv} {e : CEnv} {m : Mem}
    {x : Ident} {ty : CType} {b : Block} (h : e.get x = some (b, ty)) :
    ∃ b ofs bf, EvalSimpleLvalue ge e m (.Evar x ty) b ofs bf :=
  ⟨b, Ptrofs.zero, .Full, .esl_var_local x ty b h⟩

theorem simpleCanEval_var_global {ge : CGenv} {e : CEnv} {m : Mem}
    {x : Ident} {ty : CType} {b : Block} (hn : e.get x = none)
    (hf : Genv.findSymbol ge.genvGenv x = some b) :
    ∃ b ofs bf, EvalSimpleLvalue ge e m (.Evar x ty) b ofs bf :=
  ⟨b, Ptrofs.zero, .Full, .esl_var_global x ty b hn hf⟩

/-- The variable inversion packaged in exactly the form consumed by the
variable branch of `simple_can_eval`. -/
theorem simpleCanEval_var_of_inversion {ge : CGenv} {e : CEnv} {m : Mem}
    {x : Ident} {ty : CType}
    (h : ∃ b, e.get x = some (b, ty) ∨
      (e.get x = none ∧ Genv.findSymbol ge.genvGenv x = some b)) :
    ∃ b ofs bf, EvalSimpleLvalue ge e m (.Evar x ty) b ofs bf := by
  obtain ⟨b, h | ⟨hn, hf⟩⟩ := h
  · exact simpleCanEval_var_local h
  · exact simpleCanEval_var_global hn hf


end Cstrategy
end CompCert
