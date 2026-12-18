/-
SPDX-License-Identifier: LGPL-2.1-or-later
This file is part of the Lean 4 port of CompCert 3.17 in this package. It is a translation into Lean 4 of
`cfrontend/Csem.v`, `common/Events.v`, `common/Determinism.v`, `cfrontend/Cop.v` of CompCert 3.17.

Original notice of CompCert 3.17 `cfrontend/Csem.v`, verbatim:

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

Original notice of CompCert 3.17 `common/Determinism.v`, verbatim:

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

Original notice of CompCert 3.17 `cfrontend/Cop.v`, verbatim:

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
import CompCert.Cfrontend.Csem
import CompCert.Common.EventsRel
import CompCert.Cfrontend.CopRel

/-!
# Port of the *relational* semantics: `cfrontend/Csem.v`

`CompCert/Cfrontend/Csem.lean` holds the data definitions of `Csem.v` (the
environments, continuations, states and the pure functions `select_switch`,
`call_cont`, `find_label`, ...), because the interpreter needs them.  This file
adds what was deliberately left out: the **inductive predicates**.  They have no
executable content -- they exist to be reasoned about -- and they are what
`CompCert/Cfrontend/CexecProof.lean` proves the interpreter sound against.

Three groups, in dependency order:

1. the relational specifications of `common/Events.v` and `common/Determinism.v`
   that `Csem` builds on (`eventval_match`, `volatile_load`, `volatile_store`,
   `external_call`, `possible_trace`);
2. `cfrontend/Cop.v`'s `load_bitfield` / `store_bitfield`;
3. `cfrontend/Csem.v` proper: `deref_loc`, `assign_loc`, `alloc_variables`,
   `bind_parameters`, `cast_arguments`, `lred`, `rred`, `callred`, `context`,
   `contextlist`, `imm_safe`, `not_stuck`, `estep`, `sstep`, `step`,
   `initial_state`, `final_state`.

## Transcription conventions

* Where CompCert states a side condition as a `Prop` that this port *computes*
  as a `Bool` (`type_is_volatile`, `Genv.block_is_volatile`,
  `Genv.public_symbol`, `is_call_cont`, `Zdivide_dec`), the premise is written
  `… = true` / `… = false` against **our** definition, so that the soundness
  theorem talks about the functions the interpreter actually runs.  The one
  place this is a genuine (harmless) narrowing is Coq's `(al | n)`, rendered
  `zdivides al n = true`: `zdivides` answers `false` for `al = 0`, where Coq's
  `Z.divide 0 0` holds.  Every use site has `al >= 1`.
* `Events.v`'s `Parameter external_functions_sem` and `Parameter
  inline_assembly_sem` are axioms in Coq.  Rather than add axioms here they are
  the two fields of `ExtSpec`, threaded explicitly -- exactly as
  `Cexec.lean`'s `ExecCtx` already threads their executable counterparts
  `do_external_function` and `do_inline_assembly`.
* External-call relations use the shared `Senv` view of the C global
  environment, as in CompCert's `Events.v`.
-/

namespace CompCert

/-! ## `lib/Coqlib.v`: repetition-free lists

    `Cexec` decides this with the boolean `Cexec.listNorepet`; `Csem` states it
    as this `Prop`, as Coqlib does. -/

/-- Coqlib's `list_norepet`. -/
inductive ListNorepet {A : Type} : List A → Prop where
  | list_norepet_nil : ListNorepet []
  | list_norepet_cons (hd : A) (tl : List A) :
      hd ∉ tl → ListNorepet tl → ListNorepet (hd :: tl)

/-! ## `cfrontend/Csem.v`: reading and writing a location -/

/-- CompCert's `deref_loc`. -/
inductive DerefLoc (ge : CGenv) (ty : CType) (m : Mem) (b : Block) (ofs : Ptrofs) :
    Bitfield → Trace → Val → Prop where
  | deref_loc_value (chunk : MemoryChunk) (v : Val) :
      accessMode ty = .By_value chunk →
      typeIsVolatile ty = false →
      Mem.loadv chunk m (.Vptr b ofs) = some v →
      DerefLoc ge ty m b ofs .Full E0 v
  | deref_loc_volatile (chunk : MemoryChunk) (t : Trace) (v : Val) :
      accessMode ty = .By_value chunk →
      typeIsVolatile ty = true →
      VolatileLoad ge chunk m b ofs t v →
      DerefLoc ge ty m b ofs .Full t v
  | deref_loc_reference :
      accessMode ty = .By_reference →
      DerefLoc ge ty m b ofs .Full E0 (.Vptr b ofs)
  | deref_loc_copy :
      accessMode ty = .By_copy →
      DerefLoc ge ty m b ofs .Full E0 (.Vptr b ofs)
  | deref_loc_bitfield (sz : Intsize) (sg : Signedness) (pos width : Int) (v : Val) :
      LoadBitfield ty sz sg pos width m (.Vptr b ofs) v →
      DerefLoc ge ty m b ofs (.Bits sz sg pos width) E0 v

/-- CompCert's `assign_loc`. -/
inductive AssignLoc (ge : CGenv) (ty : CType) (m : Mem) (b : Block) (ofs : Ptrofs) :
    Bitfield → Val → Trace → Mem → Val → Prop where
  | assign_loc_value (v : Val) (chunk : MemoryChunk) (m' : Mem) :
      accessMode ty = .By_value chunk →
      typeIsVolatile ty = false →
      Mem.storev chunk m (.Vptr b ofs) v = some m' →
      AssignLoc ge ty m b ofs .Full v E0 m' v
  | assign_loc_volatile (v : Val) (chunk : MemoryChunk) (t : Trace) (m' : Mem) :
      accessMode ty = .By_value chunk →
      typeIsVolatile ty = true →
      VolatileStore ge chunk m b ofs v t m' →
      AssignLoc ge ty m b ofs .Full v t m' v
  | assign_loc_copy (b' : Block) (ofs' : Ptrofs) (bytes : List Memval) (m' : Mem) :
      accessMode ty = .By_copy →
      zdivides (alignofBlockcopy ge.genvCenv ty) (Ptrofs.unsigned ofs') = true →
      zdivides (alignofBlockcopy ge.genvCenv ty) (Ptrofs.unsigned ofs) = true →
      (b' ≠ b ∨ Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs
              ∨ Ptrofs.unsigned ofs' + sizeof ge.genvCenv ty ≤ Ptrofs.unsigned ofs
              ∨ Ptrofs.unsigned ofs + sizeof ge.genvCenv ty ≤ Ptrofs.unsigned ofs') →
      Mem.loadbytes m b' (Ptrofs.unsigned ofs') (sizeof ge.genvCenv ty) = some bytes →
      Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = some m' →
      AssignLoc ge ty m b ofs .Full (.Vptr b' ofs') E0 m' (.Vptr b' ofs')
  | assign_loc_bitfield (sz : Intsize) (sg : Signedness) (pos width : Int) (v : Val)
      (m' : Mem) (v' : Val) :
      StoreBitfield ty sz sg pos width m (.Vptr b ofs) v m' v' →
      AssignLoc ge ty m b ofs (.Bits sz sg pos width) v E0 m' v'

/-! ## `cfrontend/Csem.v`: entering a function -/

/-- CompCert's `alloc_variables`. -/
inductive AllocVariables (ge : CGenv) : CEnv → Mem → List (Ident × CType) → CEnv → Mem → Prop where
  | alloc_variables_nil (e : CEnv) (m : Mem) : AllocVariables ge e m [] e m
  | alloc_variables_cons (e : CEnv) (m : Mem) (id : Ident) (ty : CType)
      (vars : List (Ident × CType)) (m1 : Mem) (b1 : Block) (m2 : Mem) (e2 : CEnv) :
      Mem.alloc m 0 (sizeof ge.genvCenv ty) = (m1, b1) →
      AllocVariables ge (e.set id (b1, ty)) m1 vars e2 m2 →
      AllocVariables ge e m ((id, ty) :: vars) e2 m2

/-- CompCert's `bind_parameters`. -/
inductive BindParameters (ge : CGenv) (e : CEnv) :
    Mem → List (Ident × CType) → List Val → Mem → Prop where
  | bind_parameters_nil (m : Mem) : BindParameters ge e m [] [] m
  | bind_parameters_cons (m : Mem) (id : Ident) (ty : CType)
      (params : List (Ident × CType)) (v1 : Val) (vl : List Val) (v1' : Val)
      (b : Block) (m1 m2 : Mem) :
      e.get id = some (b, ty) →
      AssignLoc ge ty m b Ptrofs.zero .Full v1 E0 m1 v1' →
      BindParameters ge e m1 params vl m2 →
      BindParameters ge e m ((id, ty) :: params) (v1 :: vl) m2

/-- CompCert's `cast_arguments`. -/
inductive CastArguments (m : Mem) : Exprlist → List CType → List Val → Prop where
  | cast_args_nil : CastArguments m .Enil [] []
  | cast_args_cons (v : Val) (ty : CType) (el : Exprlist) (targ1 : CType)
      (targs : List CType) (v1 : Val) (vl : List Val) :
      semCast v ty targ1 m = some v1 → CastArguments m el targs vl →
      CastArguments m (.Econs (.Eval v ty) el) (targ1 :: targs) (v1 :: vl)

/-! ## `cfrontend/Csem.v`: head reductions -/

/-- CompCert's `lred`: head reduction for l-values. -/
inductive Lred (ge : CGenv) (e : CEnv) : Expr → Mem → Expr → Mem → Prop where
  | red_var_local (x : Ident) (ty : CType) (m : Mem) (b : Block) :
      e.get x = some (b, ty) →
      Lred ge e (.Evar x ty) m (.Eloc b Ptrofs.zero .Full ty) m
  | red_var_global (x : Ident) (ty : CType) (m : Mem) (b : Block) :
      e.get x = none →
      Genv.findSymbol ge.genvGenv x = some b →
      Lred ge e (.Evar x ty) m (.Eloc b Ptrofs.zero .Full ty) m
  | red_deref (b : Block) (ofs : Ptrofs) (ty1 ty : CType) (m : Mem) :
      Lred ge e (.Ederef (.Eval (.Vptr b ofs) ty1) ty) m (.Eloc b ofs .Full ty) m
  | red_field_struct (b : Block) (ofs : Ptrofs) (id : Ident) (co : Composite) (a : Attr)
      (f : Ident) (ty : CType) (m : Mem) (delta : Int) (bf : Bitfield) :
      ge.genvCenv.get id = some co →
      fieldOffset ge.genvCenv f co.coMembers = .OK (delta, bf) →
      Lred ge e (.Efield (.Eval (.Vptr b ofs) (.Tstruct id a)) f ty) m
                (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty) m
  | red_field_union (b : Block) (ofs : Ptrofs) (id : Ident) (co : Composite) (a : Attr)
      (f : Ident) (ty : CType) (m : Mem) (delta : Int) (bf : Bitfield) :
      ge.genvCenv.get id = some co →
      unionFieldOffset ge.genvCenv f co.coMembers = .OK (delta, bf) →
      Lred ge e (.Efield (.Eval (.Vptr b ofs) (.Tunion id a)) f ty) m
                (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty) m

/-- CompCert's `rred`: head reductions for r-values. -/
inductive Rred (S : ExtSpec) (ge : CGenv) : Expr → Mem → Trace → Expr → Mem → Prop where
  | red_rvalof (b : Block) (ofs : Ptrofs) (bf : Bitfield) (ty : CType) (m : Mem)
      (t : Trace) (v : Val) :
      DerefLoc ge ty m b ofs bf t v →
      Rred S ge (.Evalof (.Eloc b ofs bf ty) ty) m t (.Eval v ty) m
  | red_addrof (b : Block) (ofs : Ptrofs) (ty1 ty : CType) (m : Mem) :
      Rred S ge (.Eaddrof (.Eloc b ofs .Full ty1) ty) m E0 (.Eval (.Vptr b ofs) ty) m
  | red_unop (op : UnaryOperation) (v1 : Val) (ty1 ty : CType) (m : Mem) (v : Val) :
      semUnaryOperation op v1 ty1 m = some v →
      Rred S ge (.Eunop op (.Eval v1 ty1) ty) m E0 (.Eval v ty) m
  | red_binop (op : BinaryOperation) (v1 : Val) (ty1 : CType) (v2 : Val) (ty2 ty : CType)
      (m : Mem) (v : Val) :
      semBinaryOperation ge.genvCenv op v1 ty1 v2 ty2 m = some v →
      Rred S ge (.Ebinop op (.Eval v1 ty1) (.Eval v2 ty2) ty) m E0 (.Eval v ty) m
  | red_cast (ty : CType) (v1 : Val) (ty1 : CType) (m : Mem) (v : Val) :
      semCast v1 ty1 ty m = some v →
      Rred S ge (.Ecast (.Eval v1 ty1) ty) m E0 (.Eval v ty) m
  | red_seqand_true (v1 : Val) (ty1 : CType) (r2 : Expr) (ty : CType) (m : Mem) :
      boolVal v1 ty1 m = some true →
      Rred S ge (.Eseqand (.Eval v1 ty1) r2 ty) m E0 (.Eparen r2 typeBool ty) m
  | red_seqand_false (v1 : Val) (ty1 : CType) (r2 : Expr) (ty : CType) (m : Mem) :
      boolVal v1 ty1 m = some false →
      Rred S ge (.Eseqand (.Eval v1 ty1) r2 ty) m E0 (.Eval (.Vint 0) ty) m
  | red_seqor_true (v1 : Val) (ty1 : CType) (r2 : Expr) (ty : CType) (m : Mem) :
      boolVal v1 ty1 m = some true →
      Rred S ge (.Eseqor (.Eval v1 ty1) r2 ty) m E0 (.Eval (.Vint 1) ty) m
  | red_seqor_false (v1 : Val) (ty1 : CType) (r2 : Expr) (ty : CType) (m : Mem) :
      boolVal v1 ty1 m = some false →
      Rred S ge (.Eseqor (.Eval v1 ty1) r2 ty) m E0 (.Eparen r2 typeBool ty) m
  | red_condition (v1 : Val) (ty1 : CType) (r1 r2 : Expr) (ty : CType) (b : Bool) (m : Mem) :
      boolVal v1 ty1 m = some b →
      Rred S ge (.Econdition (.Eval v1 ty1) r1 r2 ty) m E0
                (.Eparen (if b then r1 else r2) ty ty) m
  | red_sizeof (ty1 ty : CType) (m : Mem) :
      Rred S ge (.Esizeof ty1 ty) m E0
                (.Eval (Val.Vptrofs (Ptrofs.repr (sizeof ge.genvCenv ty1))) ty) m
  | red_alignof (ty1 ty : CType) (m : Mem) :
      Rred S ge (.Ealignof ty1 ty) m E0
                (.Eval (Val.Vptrofs (Ptrofs.repr (alignof ge.genvCenv ty1))) ty) m
  | red_assign (b : Block) (ofs : Ptrofs) (ty1 : CType) (bf : Bitfield) (v2 : Val)
      (ty2 : CType) (m : Mem) (v : Val) (t : Trace) (m' : Mem) (v' : Val) :
      semCast v2 ty2 ty1 m = some v →
      AssignLoc ge ty1 m b ofs bf v t m' v' →
      Rred S ge (.Eassign (.Eloc b ofs bf ty1) (.Eval v2 ty2) ty1) m t (.Eval v' ty1) m'
  | red_assignop (op : BinaryOperation) (b : Block) (ofs : Ptrofs) (ty1 : CType)
      (bf : Bitfield) (v2 : Val) (ty2 tyres : CType) (m : Mem) (t : Trace) (v1 : Val) :
      DerefLoc ge ty1 m b ofs bf t v1 →
      Rred S ge (.Eassignop op (.Eloc b ofs bf ty1) (.Eval v2 ty2) tyres ty1) m t
                (.Eassign (.Eloc b ofs bf ty1)
                          (.Ebinop op (.Eval v1 ty1) (.Eval v2 ty2) tyres) ty1) m
  | red_postincr (id : IncrOrDecr) (b : Block) (ofs : Ptrofs) (ty : CType) (bf : Bitfield)
      (m : Mem) (t : Trace) (v1 : Val) (op : BinaryOperation) :
      DerefLoc ge ty m b ofs bf t v1 →
      op = (match id with | .Incr => .Oadd | .Decr => .Osub) →
      Rred S ge (.Epostincr id (.Eloc b ofs bf ty) ty) m t
                (.Ecomma (.Eassign (.Eloc b ofs bf ty)
                                   (.Ebinop op (.Eval v1 ty) (.Eval (.Vint 1) typeInt32s)
                                            (incrdecrType ty)) ty)
                         (.Eval v1 ty) ty) m
  | red_comma (v : Val) (ty1 : CType) (r2 : Expr) (ty : CType) (m : Mem) :
      Expr.typeof r2 = ty →
      Rred S ge (.Ecomma (.Eval v ty1) r2 ty) m E0 r2 m
  | red_paren (v1 : Val) (ty1 ty2 ty : CType) (m : Mem) (v : Val) :
      semCast v1 ty1 ty2 m = some v →
      Rred S ge (.Eparen (.Eval v1 ty1) ty2 ty) m E0 (.Eval v ty) m
  | red_builtin (ef : ExternalFunction) (tyargs : List CType) (el : Exprlist) (ty : CType)
      (m : Mem) (vargs : List Val) (t : Trace) (vres : Val) (m' : Mem) :
      CastArguments m el tyargs vargs →
      externalCall S ef ge vargs m t vres m' →
      Rred S ge (.Ebuiltin ef tyargs el ty) m t (.Eval vres ty) m'

/-- CompCert's `callred`: identification of function calls that can reduce. -/
inductive Callred (ge : CGenv) : Expr → Mem → CFundefC → List Val → CType → Prop where
  | red_call (vf : Val) (tyf : CType) (m : Mem) (tyargs : List CType) (tyres : CType)
      (cconv : CallingConvention) (el : Exprlist) (ty : CType) (fd : CFundefC)
      (vargs : List Val) :
      Genv.findFunct ge.genvGenv vf = some fd →
      CastArguments m el tyargs vargs →
      typeOfFundef fd = .Tfunction tyargs tyres cconv →
      classifyFun tyf = .f tyargs tyres cconv →
      Callred ge (.Ecall (.Eval vf tyf) el ty) m fd vargs ty

/-! ## `cfrontend/Csem.v`: reduction contexts -/

mutual

/-- CompCert's `context`. -/
inductive Context : Kind → Kind → (Expr → Expr) → Prop where
  | ctx_top (k : Kind) : Context k k (fun x => x)
  | ctx_deref (k : Kind) (C : Expr → Expr) (ty : CType) :
      Context k .RV C → Context k .LV (fun x => .Ederef (C x) ty)
  | ctx_field (k : Kind) (C : Expr → Expr) (f : Ident) (ty : CType) :
      Context k .RV C → Context k .LV (fun x => .Efield (C x) f ty)
  | ctx_rvalof (k : Kind) (C : Expr → Expr) (ty : CType) :
      Context k .LV C → Context k .RV (fun x => .Evalof (C x) ty)
  | ctx_addrof (k : Kind) (C : Expr → Expr) (ty : CType) :
      Context k .LV C → Context k .RV (fun x => .Eaddrof (C x) ty)
  | ctx_unop (k : Kind) (C : Expr → Expr) (op : UnaryOperation) (ty : CType) :
      Context k .RV C → Context k .RV (fun x => .Eunop op (C x) ty)
  | ctx_binop_left (k : Kind) (C : Expr → Expr) (op : BinaryOperation) (e2 : Expr)
      (ty : CType) :
      Context k .RV C → Context k .RV (fun x => .Ebinop op (C x) e2 ty)
  | ctx_binop_right (k : Kind) (C : Expr → Expr) (op : BinaryOperation) (e1 : Expr)
      (ty : CType) :
      Context k .RV C → Context k .RV (fun x => .Ebinop op e1 (C x) ty)
  | ctx_cast (k : Kind) (C : Expr → Expr) (ty : CType) :
      Context k .RV C → Context k .RV (fun x => .Ecast (C x) ty)
  | ctx_seqand (k : Kind) (C : Expr → Expr) (r2 : Expr) (ty : CType) :
      Context k .RV C → Context k .RV (fun x => .Eseqand (C x) r2 ty)
  | ctx_seqor (k : Kind) (C : Expr → Expr) (r2 : Expr) (ty : CType) :
      Context k .RV C → Context k .RV (fun x => .Eseqor (C x) r2 ty)
  | ctx_condition (k : Kind) (C : Expr → Expr) (r2 r3 : Expr) (ty : CType) :
      Context k .RV C → Context k .RV (fun x => .Econdition (C x) r2 r3 ty)
  | ctx_assign_left (k : Kind) (C : Expr → Expr) (e2 : Expr) (ty : CType) :
      Context k .LV C → Context k .RV (fun x => .Eassign (C x) e2 ty)
  | ctx_assign_right (k : Kind) (C : Expr → Expr) (e1 : Expr) (ty : CType) :
      Context k .RV C → Context k .RV (fun x => .Eassign e1 (C x) ty)
  | ctx_assignop_left (k : Kind) (C : Expr → Expr) (op : BinaryOperation) (e2 : Expr)
      (tyres ty : CType) :
      Context k .LV C → Context k .RV (fun x => .Eassignop op (C x) e2 tyres ty)
  | ctx_assignop_right (k : Kind) (C : Expr → Expr) (op : BinaryOperation) (e1 : Expr)
      (tyres ty : CType) :
      Context k .RV C → Context k .RV (fun x => .Eassignop op e1 (C x) tyres ty)
  | ctx_postincr (k : Kind) (C : Expr → Expr) (id : IncrOrDecr) (ty : CType) :
      Context k .LV C → Context k .RV (fun x => .Epostincr id (C x) ty)
  | ctx_call_left (k : Kind) (C : Expr → Expr) (el : Exprlist) (ty : CType) :
      Context k .RV C → Context k .RV (fun x => .Ecall (C x) el ty)
  | ctx_call_right (k : Kind) (C : Expr → Exprlist) (e1 : Expr) (ty : CType) :
      Contextlist k C → Context k .RV (fun x => .Ecall e1 (C x) ty)
  | ctx_builtin (k : Kind) (C : Expr → Exprlist) (ef : ExternalFunction)
      (tyargs : List CType) (ty : CType) :
      Contextlist k C → Context k .RV (fun x => .Ebuiltin ef tyargs (C x) ty)
  | ctx_comma (k : Kind) (C : Expr → Expr) (e2 : Expr) (ty : CType) :
      Context k .RV C → Context k .RV (fun x => .Ecomma (C x) e2 ty)
  | ctx_paren (k : Kind) (C : Expr → Expr) (tycast ty : CType) :
      Context k .RV C → Context k .RV (fun x => .Eparen (C x) tycast ty)

/-- CompCert's `contextlist`. -/
inductive Contextlist : Kind → (Expr → Exprlist) → Prop where
  | ctx_list_head (k : Kind) (C : Expr → Expr) (el : Exprlist) :
      Context k .RV C → Contextlist k (fun x => .Econs (C x) el)
  | ctx_list_tail (k : Kind) (C : Expr → Exprlist) (e1 : Expr) :
      Contextlist k C → Contextlist k (fun x => .Econs e1 (C x))

end

/-! ## `cfrontend/Csem.v`: safety of subexpressions -/

/-- CompCert's `imm_safe`: a subexpression is not immediately stuck. -/
inductive ImmSafe (S : ExtSpec) (ge : CGenv) (e : CEnv) : Kind → Expr → Mem → Prop where
  | imm_safe_val (v : Val) (ty : CType) (m : Mem) : ImmSafe S ge e .RV (.Eval v ty) m
  | imm_safe_loc (b : Block) (ofs : Ptrofs) (bf : Bitfield) (ty : CType) (m : Mem) :
      ImmSafe S ge e .LV (.Eloc b ofs bf ty) m
  | imm_safe_lred (to : Kind) (C : Expr → Expr) (a : Expr) (m : Mem) (a' : Expr) (m' : Mem) :
      Lred ge e a m a' m' → Context .LV to C → ImmSafe S ge e to (C a) m
  | imm_safe_rred (to : Kind) (C : Expr → Expr) (a : Expr) (m : Mem) (t : Trace)
      (a' : Expr) (m' : Mem) :
      Rred S ge a m t a' m' → Context .RV to C → ImmSafe S ge e to (C a) m
  | imm_safe_callred (to : Kind) (C : Expr → Expr) (a : Expr) (m : Mem) (fd : CFundefC)
      (args : List Val) (ty : CType) :
      Callred ge a m fd args ty → Context .RV to C → ImmSafe S ge e to (C a) m

/-- CompCert's `not_stuck`. -/
def NotStuck (S : ExtSpec) (ge : CGenv) (e : CEnv) (a : Expr) (m : Mem) : Prop :=
  ∀ (k : Kind) (C : Expr → Expr) (a' : Expr),
    Context k .RV C → a = C a' → ImmSafe S ge e k a' m

/-! ## `cfrontend/Csem.v`: the transition relation -/

/-- CompCert's `estep`: the transitions that reduce inside an expression. -/
inductive Estep (S : ExtSpec) (ge : CGenv) : CState → Trace → CState → Prop where
  | step_lred (C : Expr → Expr) (f : Function) (a : Expr) (k : Cont) (e : CEnv) (m : Mem)
      (a' : Expr) (m' : Mem) :
      Lred ge e a m a' m' →
      Context .LV .RV C →
      Estep S ge (.ExprState f (C a) k e m) E0 (.ExprState f (C a') k e m')
  | step_rred (C : Expr → Expr) (f : Function) (a : Expr) (k : Cont) (e : CEnv) (m : Mem)
      (t : Trace) (a' : Expr) (m' : Mem) :
      Rred S ge a m t a' m' →
      Context .RV .RV C →
      Estep S ge (.ExprState f (C a) k e m) t (.ExprState f (C a') k e m')
  | step_call (C : Expr → Expr) (f : Function) (a : Expr) (k : Cont) (e : CEnv) (m : Mem)
      (fd : CFundefC) (vargs : List Val) (ty : CType) :
      Callred ge a m fd vargs ty →
      Context .RV .RV C →
      Estep S ge (.ExprState f (C a) k e m) E0 (.Callstate fd vargs (.Kcall f e C ty k) m)
  | step_stuck (C : Expr → Expr) (f : Function) (a : Expr) (k : Cont) (e : CEnv) (m : Mem)
      (K : Kind) :
      Context K .RV C → ¬ ImmSafe S ge e K a m →
      Estep S ge (.ExprState f (C a) k e m) E0 .Stuckstate

/-- CompCert's `sstep`: everything else -- statements, calls, returns. -/
inductive Sstep (S : ExtSpec) (ge : CGenv) : CState → Trace → CState → Prop where
  | step_do_1 (f : Function) (x : Expr) (k : Cont) (e : CEnv) (m : Mem) :
      Sstep S ge (.State f (.Sdo x) k e m) E0 (.ExprState f x (.Kdo k) e m)
  | step_do_2 (f : Function) (v : Val) (ty : CType) (k : Cont) (e : CEnv) (m : Mem) :
      Sstep S ge (.ExprState f (.Eval v ty) (.Kdo k) e m) E0 (.State f .Sskip k e m)

  | step_seq (f : Function) (s1 s2 : Statement) (k : Cont) (e : CEnv) (m : Mem) :
      Sstep S ge (.State f (.Ssequence s1 s2) k e m) E0 (.State f s1 (.Kseq s2 k) e m)
  | step_skip_seq (f : Function) (s : Statement) (k : Cont) (e : CEnv) (m : Mem) :
      Sstep S ge (.State f .Sskip (.Kseq s k) e m) E0 (.State f s k e m)
  | step_continue_seq (f : Function) (s : Statement) (k : Cont) (e : CEnv) (m : Mem) :
      Sstep S ge (.State f .Scontinue (.Kseq s k) e m) E0 (.State f .Scontinue k e m)
  | step_break_seq (f : Function) (s : Statement) (k : Cont) (e : CEnv) (m : Mem) :
      Sstep S ge (.State f .Sbreak (.Kseq s k) e m) E0 (.State f .Sbreak k e m)

  | step_ifthenelse_1 (f : Function) (a : Expr) (s1 s2 : Statement) (k : Cont) (e : CEnv)
      (m : Mem) :
      Sstep S ge (.State f (.Sifthenelse a s1 s2) k e m) E0
                 (.ExprState f a (.Kifthenelse s1 s2 k) e m)
  | step_ifthenelse_2 (f : Function) (v : Val) (ty : CType) (s1 s2 : Statement) (k : Cont)
      (e : CEnv) (m : Mem) (b : Bool) :
      boolVal v ty m = some b →
      Sstep S ge (.ExprState f (.Eval v ty) (.Kifthenelse s1 s2 k) e m) E0
                 (.State f (if b then s1 else s2) k e m)

  | step_while (f : Function) (x : Expr) (s : Statement) (k : Cont) (e : CEnv) (m : Mem) :
      Sstep S ge (.State f (.Swhile x s) k e m) E0 (.ExprState f x (.Kwhile1 x s k) e m)
  | step_while_false (f : Function) (v : Val) (ty : CType) (x : Expr) (s : Statement)
      (k : Cont) (e : CEnv) (m : Mem) :
      boolVal v ty m = some false →
      Sstep S ge (.ExprState f (.Eval v ty) (.Kwhile1 x s k) e m) E0 (.State f .Sskip k e m)
  | step_while_true (f : Function) (v : Val) (ty : CType) (x : Expr) (s : Statement)
      (k : Cont) (e : CEnv) (m : Mem) :
      boolVal v ty m = some true →
      Sstep S ge (.ExprState f (.Eval v ty) (.Kwhile1 x s k) e m) E0
                 (.State f s (.Kwhile2 x s k) e m)
  | step_skip_or_continue_while (f : Function) (s0 : Statement) (x : Expr) (s : Statement)
      (k : Cont) (e : CEnv) (m : Mem) :
      (s0 = .Sskip ∨ s0 = .Scontinue) →
      Sstep S ge (.State f s0 (.Kwhile2 x s k) e m) E0 (.State f (.Swhile x s) k e m)
  | step_break_while (f : Function) (x : Expr) (s : Statement) (k : Cont) (e : CEnv)
      (m : Mem) :
      Sstep S ge (.State f .Sbreak (.Kwhile2 x s k) e m) E0 (.State f .Sskip k e m)

  | step_dowhile (f : Function) (a : Expr) (s : Statement) (k : Cont) (e : CEnv) (m : Mem) :
      Sstep S ge (.State f (.Sdowhile a s) k e m) E0 (.State f s (.Kdowhile1 a s k) e m)
  | step_skip_or_continue_dowhile (f : Function) (s0 : Statement) (x : Expr) (s : Statement)
      (k : Cont) (e : CEnv) (m : Mem) :
      (s0 = .Sskip ∨ s0 = .Scontinue) →
      Sstep S ge (.State f s0 (.Kdowhile1 x s k) e m) E0
                 (.ExprState f x (.Kdowhile2 x s k) e m)
  | step_dowhile_false (f : Function) (v : Val) (ty : CType) (x : Expr) (s : Statement)
      (k : Cont) (e : CEnv) (m : Mem) :
      boolVal v ty m = some false →
      Sstep S ge (.ExprState f (.Eval v ty) (.Kdowhile2 x s k) e m) E0
                 (.State f .Sskip k e m)
  | step_dowhile_true (f : Function) (v : Val) (ty : CType) (x : Expr) (s : Statement)
      (k : Cont) (e : CEnv) (m : Mem) :
      boolVal v ty m = some true →
      Sstep S ge (.ExprState f (.Eval v ty) (.Kdowhile2 x s k) e m) E0
                 (.State f (.Sdowhile x s) k e m)
  | step_break_dowhile (f : Function) (a : Expr) (s : Statement) (k : Cont) (e : CEnv)
      (m : Mem) :
      Sstep S ge (.State f .Sbreak (.Kdowhile1 a s k) e m) E0 (.State f .Sskip k e m)

  | step_for_start (f : Function) (a1 : Statement) (a2 : Expr) (a3 s : Statement) (k : Cont)
      (e : CEnv) (m : Mem) :
      a1 ≠ .Sskip →
      Sstep S ge (.State f (.Sfor a1 a2 a3 s) k e m) E0
                 (.State f a1 (.Kseq (.Sfor .Sskip a2 a3 s) k) e m)
  | step_for (f : Function) (a2 : Expr) (a3 s : Statement) (k : Cont) (e : CEnv) (m : Mem) :
      Sstep S ge (.State f (.Sfor .Sskip a2 a3 s) k e m) E0
                 (.ExprState f a2 (.Kfor2 a2 a3 s k) e m)
  | step_for_false (f : Function) (v : Val) (ty : CType) (a2 : Expr) (a3 s : Statement)
      (k : Cont) (e : CEnv) (m : Mem) :
      boolVal v ty m = some false →
      Sstep S ge (.ExprState f (.Eval v ty) (.Kfor2 a2 a3 s k) e m) E0 (.State f .Sskip k e m)
  | step_for_true (f : Function) (v : Val) (ty : CType) (a2 : Expr) (a3 s : Statement)
      (k : Cont) (e : CEnv) (m : Mem) :
      boolVal v ty m = some true →
      Sstep S ge (.ExprState f (.Eval v ty) (.Kfor2 a2 a3 s k) e m) E0
                 (.State f s (.Kfor3 a2 a3 s k) e m)
  | step_skip_or_continue_for3 (f : Function) (x : Statement) (a2 : Expr) (a3 s : Statement)
      (k : Cont) (e : CEnv) (m : Mem) :
      (x = .Sskip ∨ x = .Scontinue) →
      Sstep S ge (.State f x (.Kfor3 a2 a3 s k) e m) E0 (.State f a3 (.Kfor4 a2 a3 s k) e m)
  | step_break_for3 (f : Function) (a2 : Expr) (a3 s : Statement) (k : Cont) (e : CEnv)
      (m : Mem) :
      Sstep S ge (.State f .Sbreak (.Kfor3 a2 a3 s k) e m) E0 (.State f .Sskip k e m)
  | step_skip_for4 (f : Function) (a2 : Expr) (a3 s : Statement) (k : Cont) (e : CEnv)
      (m : Mem) :
      Sstep S ge (.State f .Sskip (.Kfor4 a2 a3 s k) e m) E0
                 (.State f (.Sfor .Sskip a2 a3 s) k e m)

  | step_return_0 (f : Function) (k : Cont) (e : CEnv) (m m' : Mem) :
      Mem.freeList m (blocksOfEnv ge e) = some m' →
      Sstep S ge (.State f (.Sreturn none) k e m) E0 (.Returnstate .Vundef (callCont k) m')
  | step_return_1 (f : Function) (x : Expr) (k : Cont) (e : CEnv) (m : Mem) :
      Sstep S ge (.State f (.Sreturn (some x)) k e m) E0 (.ExprState f x (.Kreturn k) e m)
  | step_return_2 (f : Function) (v1 : Val) (ty : CType) (k : Cont) (e : CEnv) (m : Mem)
      (v2 : Val) (m' : Mem) :
      semCast v1 ty f.fnReturn m = some v2 →
      Mem.freeList m (blocksOfEnv ge e) = some m' →
      Sstep S ge (.ExprState f (.Eval v1 ty) (.Kreturn k) e m) E0
                 (.Returnstate v2 (callCont k) m')
  | step_skip_call (f : Function) (k : Cont) (e : CEnv) (m m' : Mem) :
      isCallCont k = true →
      Mem.freeList m (blocksOfEnv ge e) = some m' →
      Sstep S ge (.State f .Sskip k e m) E0 (.Returnstate .Vundef k m')

  | step_switch (f : Function) (x : Expr) (sl : LabeledStatements) (k : Cont) (e : CEnv)
      (m : Mem) :
      Sstep S ge (.State f (.Sswitch x sl) k e m) E0 (.ExprState f x (.Kswitch1 sl k) e m)
  | step_expr_switch (f : Function) (ty : CType) (sl : LabeledStatements) (k : Cont)
      (e : CEnv) (m : Mem) (v : Val) (n : Int) :
      semSwitchArg v ty = some n →
      Sstep S ge (.ExprState f (.Eval v ty) (.Kswitch1 sl k) e m) E0
                 (.State f (seqOfLabeledStatement (selectSwitch n sl)) (.Kswitch2 k) e m)
  | step_skip_break_switch (f : Function) (x : Statement) (k : Cont) (e : CEnv) (m : Mem) :
      (x = .Sskip ∨ x = .Sbreak) →
      Sstep S ge (.State f x (.Kswitch2 k) e m) E0 (.State f .Sskip k e m)
  | step_continue_switch (f : Function) (k : Cont) (e : CEnv) (m : Mem) :
      Sstep S ge (.State f .Scontinue (.Kswitch2 k) e m) E0 (.State f .Scontinue k e m)

  | step_label (f : Function) (lbl : Label) (s : Statement) (k : Cont) (e : CEnv) (m : Mem) :
      Sstep S ge (.State f (.Slabel lbl s) k e m) E0 (.State f s k e m)
  | step_goto (f : Function) (lbl : Label) (k : Cont) (e : CEnv) (m : Mem) (s' : Statement)
      (k' : Cont) :
      findLabel lbl f.fnBody (callCont k) = some (s', k') →
      Sstep S ge (.State f (.Sgoto lbl) k e m) E0 (.State f s' k' e m)

  | step_internal_function (f : Function) (vargs : List Val) (k : Cont) (m : Mem) (e : CEnv)
      (m1 m2 : Mem) :
      ListNorepet (varNames f.fnParams ++ varNames f.fnVars) →
      AllocVariables ge emptyEnv m (f.fnParams ++ f.fnVars) e m1 →
      BindParameters ge e m1 f.fnParams vargs m2 →
      Sstep S ge (.Callstate (.Internal f) vargs k m) E0 (.State f f.fnBody k e m2)
  | step_external_function (ef : ExternalFunction) (targs : List CType) (tres : CType)
      (cc : CallingConvention) (vargs : List Val) (k : Cont) (m : Mem) (vres : Val)
      (t : Trace) (m' : Mem) :
      externalCall S ef ge vargs m t vres m' →
      Sstep S ge (.Callstate (.External ef targs tres cc) vargs k m) t
                 (.Returnstate vres k m')

  | step_returnstate (v : Val) (f : Function) (e : CEnv) (C : Expr → Expr) (ty : CType)
      (k : Cont) (m : Mem) :
      Sstep S ge (.Returnstate v (.Kcall f e C ty k) m) E0 (.ExprState f (C (.Eval v ty)) k e m)

/-- CompCert's `step`. -/
def Step (S : ExtSpec) (ge : CGenv) (st : CState) (t : Trace) (st' : CState) : Prop :=
  Estep S ge st t st' ∨ Sstep S ge st t st'

/-! ## Whole-program semantics -/

/-- CompCert's `initial_state`. -/
inductive InitialState (p : CsyntaxProgram) : CState → Prop where
  | initial_state_intro (b : Block) (f : CFundefC) (m0 : Mem) :
      Genv.initMem p.toProgram = some m0 →
      Genv.findSymbol (globalenvC p).genvGenv p.progMain = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some f →
      typeOfFundef f = .Tfunction [] typeInt32s ccDefault →
      InitialState p (.Callstate f [] .Kstop m0)

/-- CompCert's `final_state`. -/
inductive FinalState : CState → I32 → Prop where
  | final_state_intro (r : I32) (m : Mem) :
      FinalState (.Returnstate (.Vint r) .Kstop m) r

end CompCert
