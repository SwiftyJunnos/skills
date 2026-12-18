/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Clight.v`, `common/Events.v` of CompCert 3.17.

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

Original notice of CompCert 3.17 `common/Events.v`, verbatim:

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
import CompCert.Cfrontend.Clight
import CompCert.Cfrontend.CsemRel

/-!
# Relational operational semantics of Clight

This is the definitions part of CompCert 3.17's `cfrontend/Clight.v`.  As in
the Coq development, expression evaluation is big-step and pure, while
statements use a small-step transition relation.  `Step` is parameterized by
the function-entry convention, so that both `FunctionEntry1` (parameters in
memory) and `FunctionEntry2` (parameters in temporaries) are available.

External calls use the shared `Senv` view of the global environment, exactly as
in CompCert's `Events.v`.
-/

namespace CompCert
namespace ClightRel

open Clight

/-! ## Environments -/

/-- CompCert's `Clight.genv`. -/
structure GlobalEnv where
  genvGenv : Genv Clight.Fundef CType
  genvCenv : CompositeEnv

/-- External calls observe only the symbol view of a Clight global
    environment. -/
instance : Coe GlobalEnv Senv where
  coe ge := Genv.toSenv ge.genvGenv

/-- CompCert's `Clight.globalenv`. -/
def globalenv (p : Clight.Program) : GlobalEnv :=
  { genvGenv := Genv.globalenv p.toProgram, genvCenv := p.progCompEnv }

/-- Local variables map to their memory block and type. -/
abbrev Env := PTree (Block × CType)

/-- Temporaries are non-addressable values. -/
abbrev TempEnv := PTree Val

def emptyEnv : Env := PTree.empty

/-! ## Location accesses -/

inductive DerefLoc (ty : CType) (m : Mem) (b : Block) (ofs : Ptrofs) :
    Bitfield → Val → Prop where
  | deref_loc_value (chunk : MemoryChunk) (v : Val) :
      accessMode ty = .By_value chunk →
      Mem.loadv chunk m (.Vptr b ofs) = some v →
      DerefLoc ty m b ofs .Full v
  | deref_loc_reference :
      accessMode ty = .By_reference →
      DerefLoc ty m b ofs .Full (.Vptr b ofs)
  | deref_loc_copy :
      accessMode ty = .By_copy →
      DerefLoc ty m b ofs .Full (.Vptr b ofs)
  | deref_loc_bitfield (sz : Intsize) (sg : Signedness) (pos width : Int) (v : Val) :
      LoadBitfield ty sz sg pos width m (.Vptr b ofs) v →
      DerefLoc ty m b ofs (.Bits sz sg pos width) v

inductive AssignLoc (ce : CompositeEnv) (ty : CType) (m : Mem) (b : Block)
    (ofs : Ptrofs) : Bitfield → Val → Mem → Prop where
  | assign_loc_value (v : Val) (chunk : MemoryChunk) (m' : Mem) :
      accessMode ty = .By_value chunk →
      Mem.storev chunk m (.Vptr b ofs) v = some m' →
      AssignLoc ce ty m b ofs .Full v m'
  | assign_loc_copy (b' : Block) (ofs' : Ptrofs) (bytes : List Memval) (m' : Mem) :
      accessMode ty = .By_copy →
      (sizeof ce ty > 0 → zdivides (alignofBlockcopy ce ty) (Ptrofs.unsigned ofs') = true) →
      (sizeof ce ty > 0 → zdivides (alignofBlockcopy ce ty) (Ptrofs.unsigned ofs) = true) →
      (b' ≠ b ∨ Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs
              ∨ Ptrofs.unsigned ofs' + sizeof ce ty ≤ Ptrofs.unsigned ofs
              ∨ Ptrofs.unsigned ofs + sizeof ce ty ≤ Ptrofs.unsigned ofs') →
      Mem.loadbytes m b' (Ptrofs.unsigned ofs') (sizeof ce ty) = some bytes →
      Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = some m' →
      AssignLoc ce ty m b ofs .Full (.Vptr b' ofs') m'
  | assign_loc_bitfield (sz : Intsize) (sg : Signedness) (pos width : Int) (v : Val)
      (m' : Mem) (v' : Val) :
      StoreBitfield ty sz sg pos width m (.Vptr b ofs) v m' v' →
      AssignLoc ce ty m b ofs (.Bits sz sg pos width) v m'

/-! ## Function-local storage -/

inductive AllocVariables (ge : GlobalEnv) :
    Env → Mem → List (Ident × CType) → Env → Mem → Prop where
  | alloc_variables_nil (e : Env) (m : Mem) : AllocVariables ge e m [] e m
  | alloc_variables_cons (e : Env) (m : Mem) (id : Ident) (ty : CType)
      (vars : List (Ident × CType)) (m1 : Mem) (b1 : Block) (m2 : Mem) (e2 : Env) :
      Mem.alloc m 0 (sizeof ge.genvCenv ty) = (m1, b1) →
      AllocVariables ge (e.set id (b1, ty)) m1 vars e2 m2 →
      AllocVariables ge e m ((id, ty) :: vars) e2 m2

inductive BindParameters (ge : GlobalEnv) (e : Env) :
    Mem → List (Ident × CType) → List Val → Mem → Prop where
  | bind_parameters_nil (m : Mem) : BindParameters ge e m [] [] m
  | bind_parameters_cons (m : Mem) (id : Ident) (ty : CType)
      (params : List (Ident × CType)) (v1 : Val) (vl : List Val)
      (b : Block) (m1 m2 : Mem) :
      e.get id = some (b, ty) →
      AssignLoc ge.genvCenv ty m b Ptrofs.zero .Full v1 m1 →
      BindParameters ge e m1 params vl m2 →
      BindParameters ge e m ((id, ty) :: params) (v1 :: vl) m2

def createUndefTemps : List (Ident × CType) → TempEnv
  | [] => PTree.empty
  | (id, _) :: temps => (createUndefTemps temps).set id .Vundef

def bindParameterTemps : List (Ident × CType) → List Val → TempEnv → Option TempEnv
  | [], [], le => some le
  | (id, _) :: formals, v :: args, le => bindParameterTemps formals args (le.set id v)
  | _, _, _ => none

def blockOfBinding (ge : GlobalEnv) : Ident × (Block × CType) → Block × Int × Int
  | (_, (b, ty)) => (b, 0, sizeof ge.genvCenv ty)

def blocksOfEnv (ge : GlobalEnv) (e : Env) : List (Block × Int × Int) :=
  e.elements.map (blockOfBinding ge)

def setOptTemp (optid : Option Ident) (v : Val) (le : TempEnv) : TempEnv :=
  match optid with
  | none => le
  | some id => le.set id v

/-! ## Switches -/

def selectSwitchDefault : Clight.LabeledStatements → Clight.LabeledStatements
  | .LSnil => .LSnil
  | sl@(.LScons none _ _) => sl
  | .LScons (some _) _ sl => selectSwitchDefault sl

def selectSwitchCase (n : Int) : Clight.LabeledStatements → Option Clight.LabeledStatements
  | .LSnil => none
  | .LScons none _ sl => selectSwitchCase n sl
  | sl@(.LScons (some c) _ rest) => if c == n then some sl else selectSwitchCase n rest

def selectSwitch (n : Int) (sl : Clight.LabeledStatements) : Clight.LabeledStatements :=
  (selectSwitchCase n sl).getD (selectSwitchDefault sl)

def seqOfLabeledStatement : Clight.LabeledStatements → Clight.Statement
  | .LSnil => .Sskip
  | .LScons _ s sl => .Ssequence s (seqOfLabeledStatement sl)

/-! ## Evaluation of pure expressions -/

mutual

inductive EvalExpr (ge : GlobalEnv) (e : Env) (le : TempEnv) (m : Mem) :
    Clight.Expr → Val → Prop where
  | eval_Econst_int (i : I32) (ty : CType) :
      EvalExpr ge e le m (.Econst_int i ty) (.Vint i)
  | eval_Econst_float (f : CFloat) (ty : CType) :
      EvalExpr ge e le m (.Econst_float f ty) (.Vfloat f)
  | eval_Econst_single (f : CFloat32) (ty : CType) :
      EvalExpr ge e le m (.Econst_single f ty) (.Vsingle f)
  | eval_Econst_long (i : I64) (ty : CType) :
      EvalExpr ge e le m (.Econst_long i ty) (.Vlong i)
  | eval_Etempvar (id : Ident) (ty : CType) (v : Val) :
      le.get id = some v → EvalExpr ge e le m (.Etempvar id ty) v
  | eval_Eaddrof (a : Clight.Expr) (ty : CType) (loc : Block) (ofs : Ptrofs) :
      EvalLvalue ge e le m a loc ofs .Full →
      EvalExpr ge e le m (.Eaddrof a ty) (.Vptr loc ofs)
  | eval_Eunop (op : UnaryOperation) (a : Clight.Expr) (ty : CType) (v1 v : Val) :
      EvalExpr ge e le m a v1 →
      semUnaryOperation op v1 a.typeof m = some v →
      EvalExpr ge e le m (.Eunop op a ty) v
  | eval_Ebinop (op : BinaryOperation) (a1 a2 : Clight.Expr) (ty : CType)
      (v1 v2 v : Val) :
      EvalExpr ge e le m a1 v1 → EvalExpr ge e le m a2 v2 →
      semBinaryOperation ge.genvCenv op v1 a1.typeof v2 a2.typeof m = some v →
      EvalExpr ge e le m (.Ebinop op a1 a2 ty) v
  | eval_Ecast (a : Clight.Expr) (ty : CType) (v1 v : Val) :
      EvalExpr ge e le m a v1 → semCast v1 a.typeof ty m = some v →
      EvalExpr ge e le m (.Ecast a ty) v
  | eval_Esizeof (ty1 ty : CType) :
      EvalExpr ge e le m (.Esizeof ty1 ty) (.Vptrofs (Ptrofs.repr (sizeof ge.genvCenv ty1)))
  | eval_Ealignof (ty1 ty : CType) :
      EvalExpr ge e le m (.Ealignof ty1 ty) (.Vptrofs (Ptrofs.repr (alignof ge.genvCenv ty1)))
  | eval_Elvalue (a : Clight.Expr) (loc : Block) (ofs : Ptrofs) (bf : Bitfield) (v : Val) :
      EvalLvalue ge e le m a loc ofs bf →
      DerefLoc a.typeof m loc ofs bf v →
      EvalExpr ge e le m a v

inductive EvalLvalue (ge : GlobalEnv) (e : Env) (le : TempEnv) (m : Mem) :
    Clight.Expr → Block → Ptrofs → Bitfield → Prop where
  | eval_Evar_local (id : Ident) (l : Block) (ty : CType) :
      e.get id = some (l, ty) →
      EvalLvalue ge e le m (.Evar id ty) l Ptrofs.zero .Full
  | eval_Evar_global (id : Ident) (l : Block) (ty : CType) :
      e.get id = none → Genv.findSymbol ge.genvGenv id = some l →
      EvalLvalue ge e le m (.Evar id ty) l Ptrofs.zero .Full
  | eval_Ederef (a : Clight.Expr) (ty : CType) (l : Block) (ofs : Ptrofs) :
      EvalExpr ge e le m a (.Vptr l ofs) →
      EvalLvalue ge e le m (.Ederef a ty) l ofs .Full
  | eval_Efield_struct (a : Clight.Expr) (i : Ident) (ty : CType) (l : Block)
      (ofs : Ptrofs) (id : Ident) (co : Composite) (att : Attr) (delta : Int)
      (bf : Bitfield) :
      EvalExpr ge e le m a (.Vptr l ofs) → a.typeof = .Tstruct id att →
      ge.genvCenv.get id = some co →
      fieldOffset ge.genvCenv i co.coMembers = .OK (delta, bf) →
      EvalLvalue ge e le m (.Efield a i ty) l (Ptrofs.add ofs (Ptrofs.repr delta)) bf
  | eval_Efield_union (a : Clight.Expr) (i : Ident) (ty : CType) (l : Block)
      (ofs : Ptrofs) (id : Ident) (co : Composite) (att : Attr) (delta : Int)
      (bf : Bitfield) :
      EvalExpr ge e le m a (.Vptr l ofs) → a.typeof = .Tunion id att →
      ge.genvCenv.get id = some co →
      unionFieldOffset ge.genvCenv i co.coMembers = .OK (delta, bf) →
      EvalLvalue ge e le m (.Efield a i ty) l (Ptrofs.add ofs (Ptrofs.repr delta)) bf

end

inductive EvalExprlist (ge : GlobalEnv) (e : Env) (le : TempEnv) (m : Mem) :
    List Clight.Expr → List CType → List Val → Prop where
  | eval_Enil : EvalExprlist ge e le m [] [] []
  | eval_Econs (a : Clight.Expr) (bl : List Clight.Expr) (ty : CType)
      (tyl : List CType) (v1 v2 : Val) (vl : List Val) :
      EvalExpr ge e le m a v1 → semCast v1 a.typeof ty m = some v2 →
      EvalExprlist ge e le m bl tyl vl →
      EvalExprlist ge e le m (a :: bl) (ty :: tyl) (v2 :: vl)

/-! ## Continuations, states, and labels -/

inductive Cont where
  | Kstop
  | Kseq (s : Clight.Statement) (k : Cont)
  | Kloop1 (s1 s2 : Clight.Statement) (k : Cont)
  | Kloop2 (s1 s2 : Clight.Statement) (k : Cont)
  | Kswitch (k : Cont)
  | Kcall (optid : Option Ident) (f : Clight.Function) (e : Env) (le : TempEnv) (k : Cont)

instance : Inhabited Cont := ⟨.Kstop⟩

def callCont : Cont → Cont
  | .Kseq _ k | .Kloop1 _ _ k | .Kloop2 _ _ k | .Kswitch k => callCont k
  | k => k

def IsCallCont : Cont → Prop
  | .Kstop | .Kcall _ _ _ _ _ => True
  | _ => False

inductive State where
  | State (f : Clight.Function) (s : Clight.Statement) (k : Cont)
      (e : Env) (le : TempEnv) (m : Mem)
  | Callstate (fd : Clight.Fundef) (args : List Val) (k : Cont) (m : Mem)
  | Returnstate (res : Val) (k : Cont) (m : Mem)

instance : Inhabited State := ⟨.Returnstate .Vundef .Kstop Mem.empty⟩

mutual

def findLabel (lbl : Clight.Label) (s : Clight.Statement) (k : Cont) :
    Option (Clight.Statement × Cont) :=
  match s with
  | .Ssequence s1 s2 =>
      match findLabel lbl s1 (.Kseq s2 k) with
      | some sk => some sk
      | none => findLabel lbl s2 k
  | .Sifthenelse _ s1 s2 =>
      match findLabel lbl s1 k with
      | some sk => some sk
      | none => findLabel lbl s2 k
  | .Sloop s1 s2 =>
      match findLabel lbl s1 (.Kloop1 s1 s2 k) with
      | some sk => some sk
      | none => findLabel lbl s2 (.Kloop2 s1 s2 k)
  | .Sswitch _ sl => findLabelLs lbl sl (.Kswitch k)
  | .Slabel lbl' s' => if lbl == lbl' then some (s', k) else findLabel lbl s' k
  | _ => none

def findLabelLs (lbl : Clight.Label) (sl : Clight.LabeledStatements) (k : Cont) :
    Option (Clight.Statement × Cont) :=
  match sl with
  | .LSnil => none
  | .LScons _ s sl' =>
      match findLabel lbl s (.Kseq (seqOfLabeledStatement sl') k) with
      | some sk => some sk
      | none => findLabelLs lbl sl' k

end

/-! ## Transition semantics -/

abbrev FunctionEntry :=
  GlobalEnv → Clight.Function → List Val → Mem → Env → TempEnv → Mem → Prop

inductive Step (externalCall : ExtSpec) (ge : GlobalEnv)
    (functionEntry : FunctionEntry) : State → Trace → State → Prop where
  | step_assign (f : Clight.Function) (a1 a2 : Clight.Expr) (k : Cont)
      (e : Env) (le : TempEnv) (m : Mem) (loc : Block) (ofs : Ptrofs)
      (bf : Bitfield) (v2 v : Val) (m' : Mem) :
      EvalLvalue ge e le m a1 loc ofs bf → EvalExpr ge e le m a2 v2 →
      semCast v2 a2.typeof a1.typeof m = some v →
      AssignLoc ge.genvCenv a1.typeof m loc ofs bf v m' →
      Step externalCall ge functionEntry (.State f (.Sassign a1 a2) k e le m) E0
        (.State f .Sskip k e le m')
  | step_set (f : Clight.Function) (id : Ident) (a : Clight.Expr) (k : Cont)
      (e : Env) (le : TempEnv) (m : Mem) (v : Val) :
      EvalExpr ge e le m a v →
      Step externalCall ge functionEntry (.State f (.Sset id a) k e le m) E0
        (.State f .Sskip k e (le.set id v) m)
  | step_call (f : Clight.Function) (optid : Option Ident) (a : Clight.Expr)
      (al : List Clight.Expr) (k : Cont) (e : Env) (le : TempEnv) (m : Mem)
      (tyargs : List CType) (tyres : CType) (cconv : CallingConvention)
      (vf : Val) (vargs : List Val) (fd : Clight.Fundef) :
      classifyFun a.typeof = .f tyargs tyres cconv → EvalExpr ge e le m a vf →
      EvalExprlist ge e le m al tyargs vargs →
      Genv.findFunct ge.genvGenv vf = some fd →
      Clight.typeOfFundef fd = .Tfunction tyargs tyres cconv →
      Step externalCall ge functionEntry (.State f (.Scall optid a al) k e le m) E0
        (.Callstate fd vargs (.Kcall optid f e le k) m)
  | step_builtin (f : Clight.Function) (optid : Option Ident) (ef : ExternalFunction)
      (tyargs : List CType) (al : List Clight.Expr) (k : Cont) (e : Env)
      (le : TempEnv) (m : Mem) (vargs : List Val) (t : Trace) (vres : Val) (m' : Mem) :
      EvalExprlist ge e le m al tyargs vargs →
      CompCert.externalCall externalCall ef ge vargs m t vres m' →
      Step externalCall ge functionEntry (.State f (.Sbuiltin optid ef tyargs al) k e le m) t
        (.State f .Sskip k e (setOptTemp optid vres le) m')
  | step_seq (f : Clight.Function) (s1 s2 : Clight.Statement) (k : Cont)
      (e : Env) (le : TempEnv) (m : Mem) :
      Step externalCall ge functionEntry (.State f (.Ssequence s1 s2) k e le m) E0
        (.State f s1 (.Kseq s2 k) e le m)
  | step_skip_seq (f : Clight.Function) (s : Clight.Statement) (k : Cont)
      (e : Env) (le : TempEnv) (m : Mem) :
      Step externalCall ge functionEntry (.State f .Sskip (.Kseq s k) e le m) E0
        (.State f s k e le m)
  | step_continue_seq (f : Clight.Function) (s : Clight.Statement) (k : Cont)
      (e : Env) (le : TempEnv) (m : Mem) :
      Step externalCall ge functionEntry (.State f .Scontinue (.Kseq s k) e le m) E0
        (.State f .Scontinue k e le m)
  | step_break_seq (f : Clight.Function) (s : Clight.Statement) (k : Cont)
      (e : Env) (le : TempEnv) (m : Mem) :
      Step externalCall ge functionEntry (.State f .Sbreak (.Kseq s k) e le m) E0
        (.State f .Sbreak k e le m)
  | step_ifthenelse (f : Clight.Function) (a : Clight.Expr) (s1 s2 : Clight.Statement)
      (k : Cont) (e : Env) (le : TempEnv) (m : Mem) (v1 : Val) (b : Bool) :
      EvalExpr ge e le m a v1 → boolVal v1 a.typeof m = some b →
      Step externalCall ge functionEntry (.State f (.Sifthenelse a s1 s2) k e le m) E0
        (.State f (if b then s1 else s2) k e le m)
  | step_loop (f : Clight.Function) (s1 s2 : Clight.Statement) (k : Cont)
      (e : Env) (le : TempEnv) (m : Mem) :
      Step externalCall ge functionEntry (.State f (.Sloop s1 s2) k e le m) E0
        (.State f s1 (.Kloop1 s1 s2 k) e le m)
  | step_skip_or_continue_loop1 (f : Clight.Function) (s1 s2 x : Clight.Statement)
      (k : Cont) (e : Env) (le : TempEnv) (m : Mem) :
      (x = .Sskip ∨ x = .Scontinue) →
      Step externalCall ge functionEntry (.State f x (.Kloop1 s1 s2 k) e le m) E0
        (.State f s2 (.Kloop2 s1 s2 k) e le m)
  | step_break_loop1 (f : Clight.Function) (s1 s2 : Clight.Statement) (k : Cont)
      (e : Env) (le : TempEnv) (m : Mem) :
      Step externalCall ge functionEntry (.State f .Sbreak (.Kloop1 s1 s2 k) e le m) E0
        (.State f .Sskip k e le m)
  | step_skip_loop2 (f : Clight.Function) (s1 s2 : Clight.Statement) (k : Cont)
      (e : Env) (le : TempEnv) (m : Mem) :
      Step externalCall ge functionEntry (.State f .Sskip (.Kloop2 s1 s2 k) e le m) E0
        (.State f (.Sloop s1 s2) k e le m)
  | step_break_loop2 (f : Clight.Function) (s1 s2 : Clight.Statement) (k : Cont)
      (e : Env) (le : TempEnv) (m : Mem) :
      Step externalCall ge functionEntry (.State f .Sbreak (.Kloop2 s1 s2 k) e le m) E0
        (.State f .Sskip k e le m)
  | step_return_0 (f : Clight.Function) (k : Cont) (e : Env) (le : TempEnv)
      (m m' : Mem) :
      Mem.freeList m (blocksOfEnv ge e) = some m' →
      Step externalCall ge functionEntry (.State f (.Sreturn none) k e le m) E0
        (.Returnstate .Vundef (callCont k) m')
  | step_return_1 (f : Clight.Function) (a : Clight.Expr) (k : Cont) (e : Env)
      (le : TempEnv) (m : Mem) (v v' : Val) (m' : Mem) :
      EvalExpr ge e le m a v → semCast v a.typeof f.fnReturn m = some v' →
      Mem.freeList m (blocksOfEnv ge e) = some m' →
      Step externalCall ge functionEntry (.State f (.Sreturn (some a)) k e le m) E0
        (.Returnstate v' (callCont k) m')
  | step_skip_call (f : Clight.Function) (k : Cont) (e : Env) (le : TempEnv)
      (m m' : Mem) :
      IsCallCont k → Mem.freeList m (blocksOfEnv ge e) = some m' →
      Step externalCall ge functionEntry (.State f .Sskip k e le m) E0
        (.Returnstate .Vundef k m')
  | step_switch (f : Clight.Function) (a : Clight.Expr) (sl : Clight.LabeledStatements)
      (k : Cont) (e : Env) (le : TempEnv) (m : Mem) (v : Val) (n : Int) :
      EvalExpr ge e le m a v → semSwitchArg v a.typeof = some n →
      Step externalCall ge functionEntry (.State f (.Sswitch a sl) k e le m) E0
        (.State f (seqOfLabeledStatement (selectSwitch n sl)) (.Kswitch k) e le m)
  | step_skip_break_switch (f : Clight.Function) (x : Clight.Statement) (k : Cont)
      (e : Env) (le : TempEnv) (m : Mem) :
      (x = .Sskip ∨ x = .Sbreak) →
      Step externalCall ge functionEntry (.State f x (.Kswitch k) e le m) E0
        (.State f .Sskip k e le m)
  | step_continue_switch (f : Clight.Function) (k : Cont) (e : Env) (le : TempEnv)
      (m : Mem) :
      Step externalCall ge functionEntry (.State f .Scontinue (.Kswitch k) e le m) E0
        (.State f .Scontinue k e le m)
  | step_label (f : Clight.Function) (lbl : Clight.Label) (s : Clight.Statement)
      (k : Cont) (e : Env) (le : TempEnv) (m : Mem) :
      Step externalCall ge functionEntry (.State f (.Slabel lbl s) k e le m) E0
        (.State f s k e le m)
  | step_goto (f : Clight.Function) (lbl : Clight.Label) (k : Cont) (e : Env)
      (le : TempEnv) (m : Mem) (s' : Clight.Statement) (k' : Cont) :
      findLabel lbl f.fnBody (callCont k) = some (s', k') →
      Step externalCall ge functionEntry (.State f (.Sgoto lbl) k e le m) E0
        (.State f s' k' e le m)
  | step_internal_function (f : Clight.Function) (vargs : List Val) (k : Cont)
      (m : Mem) (e : Env) (le : TempEnv) (m1 : Mem) :
      functionEntry ge f vargs m e le m1 →
      Step externalCall ge functionEntry (.Callstate (.Internal f) vargs k m) E0
        (.State f f.fnBody k e le m1)
  | step_external_function (ef : ExternalFunction) (targs : List CType) (tres : CType)
      (cconv : CallingConvention) (vargs : List Val) (k : Cont) (m : Mem)
      (vres : Val) (t : Trace) (m' : Mem) :
      CompCert.externalCall externalCall ef ge vargs m t vres m' →
      Step externalCall ge functionEntry (.Callstate (.External ef targs tres cconv) vargs k m) t
        (.Returnstate vres k m')
  | step_returnstate (v : Val) (optid : Option Ident) (f : Clight.Function)
      (e : Env) (le : TempEnv) (k : Cont) (m : Mem) :
      Step externalCall ge functionEntry (.Returnstate v (.Kcall optid f e le k) m) E0
        (.State f .Sskip k e (setOptTemp optid v le) m)

/-! ## Whole-program boundary and the two entry conventions -/

inductive InitialState (p : Clight.Program) : State → Prop where
  | initial_state_intro (b : Block) (f : Clight.Fundef) (m0 : Mem) :
      Genv.initMem p.toProgram = some m0 →
      Genv.findSymbol (globalenv p).genvGenv p.progMain = some b →
      Genv.findFunctPtr (globalenv p).genvGenv b = some f →
      Clight.typeOfFundef f = .Tfunction [] typeInt32s ccDefault →
      InitialState p (.Callstate f [] .Kstop m0)

inductive FinalState : State → I32 → Prop where
  | final_state_intro (r : I32) (m : Mem) :
      FinalState (.Returnstate (.Vint r) .Kstop m) r

def ListDisjoint {α : Type} (l1 l2 : List α) : Prop :=
  ∀ x, x ∈ l1 → x ∉ l2

inductive FunctionEntry1 (ge : GlobalEnv) (f : Clight.Function) (vargs : List Val)
    (m : Mem) (e : Env) (le : TempEnv) (m' : Mem) : Prop where
  | function_entry1_intro (m1 : Mem) :
      ListNorepet (Clight.varNames f.fnParams ++ Clight.varNames f.fnVars) →
      AllocVariables ge emptyEnv m (f.fnParams ++ f.fnVars) e m1 →
      BindParameters ge e m1 f.fnParams vargs m' →
      le = createUndefTemps f.fnTemps →
      FunctionEntry1 ge f vargs m e le m'

inductive FunctionEntry2 (ge : GlobalEnv) (f : Clight.Function) (vargs : List Val)
    (m : Mem) (e : Env) (le : TempEnv) (m' : Mem) : Prop where
  | function_entry2_intro :
      ListNorepet (Clight.varNames f.fnVars) →
      ListNorepet (Clight.varNames f.fnParams) →
      ListDisjoint (Clight.varNames f.fnParams) (Clight.varNames f.fnTemps) →
      AllocVariables ge emptyEnv m f.fnVars e m' →
      bindParameterTemps f.fnParams vargs (createUndefTemps f.fnTemps) = some le →
      FunctionEntry2 ge f vargs m e le m'

abbrev Step1 (externalCall : ExtSpec) (ge : GlobalEnv) :=
  Step externalCall ge FunctionEntry1

abbrev Step2 (externalCall : ExtSpec) (ge : GlobalEnv) :=
  Step externalCall ge FunctionEntry2

end ClightRel
end CompCert
