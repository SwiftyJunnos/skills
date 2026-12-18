/-
SPDX-License-Identifier: LGPL-2.1-or-later
Copyright (c) 2026 Meta Platforms, Inc. and affiliates (translation and modifications).
This file is part of the verifier of this package. It translates into Lean 4 statements and proofs of
`cfrontend/Cstrategy.v` of CompCert 3.17, over the Lean 4 port of CompCert 3.17 in compcert-port/ of this package.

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

MODIFICATION NOTICE (GNU LGPL 2.1, section 2(b)): this file was written for the verifier of
the development repository of this package by translating statements and proofs of the files above from
Coq into Lean 4 and modifying them (adapted to Lean 4 and to the Lean port of CompCert of this package,
with definitions and proofs added or changed for the verifier); changes made
from 2026-11-04 to 2026-12-10 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.Cstrategy

/-!
# Big-step semantics of the CompCert C reduction strategy (definitions)

Port of the terminating part of section `BIGSTEP` of CompCert 3.17
`cfrontend/Cstrategy.v` (LGPL-2.1+; used here under the LGPL),
Coq lines 1606–1915: outcomes, `outcome_result_value`, and the mutual inductive
big-step relations `eval_expression`, `eval_expr`, `eval_exprlist`, `exec_stmt`,
`eval_funcall`, plus `bigstep_program_terminates` (Coq line 3016, just after the section).
The divergence half (`evalinf_*`, `execinf_stmt`, `evalinf_funcall`, Coq lines 1916–2118, and
`evalinf_funcall_steps` with its helpers, about 2680–3011) is not ported: the verifier proves
partial correctness only.

## Coverage: no rule for `Slabel`, `Sgoto`, `Ebuiltin` (as in Coq)

Coq's big-step relations, and therefore these, have **no rule** for the statements `Slabel`
and `Sgoto` nor for the expression `Ebuiltin` (nor for the run-time forms `Eloc`, `Eparen`).
A function whose execution goes through a labelled statement — even in normal flow, without
executing a `goto` — or through a `goto` or a builtin call has **no `EvalFuncall`
derivation**.  This is a real restriction on the verifier's corpus (measured by review
`csd-bigstep-review2`, 2026-11-04): 43 of about 1,830 functions of `verifier/libs/*/safec` use
`goto`, plus miniz `tinfl_decompress` (through its `TINFL_CR_*` macros); 59 of the 147
generated `Testing/*Src.lean` files contain `Sgoto`/`Slabel`; the affected functions include
zlib `inflate`/`inflate_fast`, bzip2 `BZ2_decompress`, the lz4 decompressors, OpenSSL ASN.1
decoders, cJSON `parse_number` and libpng.  `Ebuiltin` occurs only in test drivers (`printf`).
Run-existence proofs for such functions (M7) must be done on small steps; the big-step
relations remain a derived rule for goto-free leaves (`exec_stmt_to_steps` ends in an
arbitrary continuation).

The relations are stated against the port's definitions as they are
(`CompCert.Cfrontend.{Csyntax,Csem,CsemRel,Cstrategy}`): simple expressions are
evaluated by the port's `Cstrategy.EvalSimpleRvalue` / `EvalSimpleLvalue` /
`EvalSimpleList`, memory accesses by `DerefLoc` / `AssignLoc`.

## Name mapping (Coq → Lean)

| Coq (`Cstrategy.v`, section `BIGSTEP`) | Lean (this module) |
|---|---|
| `outcome` (`Out_break`, `Out_continue`, `Out_normal`, `Out_return`) | `Outcome` (`.break`, `.continue`, `.normal`, `.return`) |
| `out_normal_or_continue` | `OutNormalOrContinue` |
| `out_break_or_return` | `OutBreakOrReturn` |
| `outcome_switch` | `Outcome.switch` |
| `outcome_result_value` | `OutcomeResultValue` |
| `eval_expression ge` | `EvalExpression S ge` |
| `eval_expr ge` | `EvalExpr S ge` |
| `eval_exprlist ge` | `EvalExprlist S ge` |
| `exec_stmt ge` | `ExecStmt S ge` |
| `eval_funcall ge` | `EvalFuncall S ge` |
| `bigstep_program_terminates` | `ProgramTerminates S` |
| constructor `eval_X` / `exec_X` | constructor `eval_X` / `exec_X` (same names) |
| `eval_simple_rvalue ge` / `eval_simple_lvalue ge` / `eval_simple_list ge` | `Cstrategy.EvalSimpleRvalue ge` / `EvalSimpleLvalue ge` / `EvalSimpleList ge` (port) |
| `deref_loc` / `assign_loc` | `DerefLoc` / `AssignLoc` (port) |
| `external_call ef ge` | `externalCall S ef ge` (port; `S : ExtSpec` replaces Coq's axiomatised external semantics) |
| `sem_binary_operation ge`, `sem_incrdecr ge` | `semBinaryOperation ge.genvCenv`, `semIncrdecr ge.genvCenv` |
| `Genv.find_funct ge` | `Genv.findFunct ge.genvGenv` |
| `t1 ** t2`, `E0` | `t1 ++ t2`, `E0` |

The only addition is the parameter `S : ExtSpec` of every relation (the port threads the
external-call semantics explicitly instead of Coq's `Parameter`s).
-/

namespace SafeCompCert
namespace CsemDirect
namespace Bigstep

open CompCert
open CompCert.Cstrategy

/-! ## Outcomes -/

/-- CompCert's `outcome`: how the execution of a statement terminated. -/
inductive Outcome where
  /-- terminated by `break` -/
  | break
  /-- terminated by `continue` -/
  | continue
  /-- terminated normally -/
  | normal
  /-- terminated by `return`, with the returned value and the type of the returned
      expression (`none` for `return;`) -/
  | return (ov : Option (Val × CType))

/-- CompCert's `out_normal_or_continue`. -/
inductive OutNormalOrContinue : Outcome → Prop where
  | normal : OutNormalOrContinue .normal
  | continue : OutNormalOrContinue .continue

/-- CompCert's `out_break_or_return`: the outcome of a loop whose body ended by `break`
    or `return`. -/
inductive OutBreakOrReturn : Outcome → Outcome → Prop where
  | break : OutBreakOrReturn .break .normal
  | return (ov : Option (Val × CType)) : OutBreakOrReturn (.return ov) (.return ov)

/-- CompCert's `outcome_switch`: a `break` out of a `switch` is a normal termination. -/
def Outcome.switch : Outcome → Outcome
  | .break => .normal
  | o => o

/-- CompCert's `outcome_result_value out t v m`: the value `v` returned by a function of
    return type `t` whose body terminated with outcome `out` in memory `m`. -/
def OutcomeResultValue (out : Outcome) (t : CType) (v : Val) (m : Mem) : Prop :=
  match out, t with
  | .normal, .Tvoid => v = .Vundef
  | .return none, .Tvoid => v = .Vundef
  | .return (some (v', ty')), ty => ty ≠ .Tvoid ∧ semCast v' ty' ty m = some v
  | _, _ => False

/-! ## The big-step relations -/

mutual

/-- CompCert's `eval_expression S ge e m a t m' v`: the complex expression `a` evaluates,
    left to right, to the value `v`, from memory `m` to memory `m'`, with trace `t`. -/
inductive EvalExpression (S : ExtSpec) (ge : CGenv) :
    CEnv → Mem → Expr → Trace → Mem → Val → Prop where
  | eval_expression_intro (e : CEnv) (m : Mem) (a : Expr) (t : Trace) (m' : Mem)
      (a' : Expr) (v : Val) :
      EvalExpr S ge e m .RV a t m' a' → EvalSimpleRvalue ge e m' a' v →
      EvalExpression S ge e m a t m' v

/-- CompCert's `eval_expr S ge e m K a t m' a'`: the effectful subexpressions of `a`
    (in position `K`) are evaluated, which turns `a` into the simple expression `a'`. -/
inductive EvalExpr (S : ExtSpec) (ge : CGenv) :
    CEnv → Mem → Kind → Expr → Trace → Mem → Expr → Prop where
  | eval_val (e : CEnv) (m : Mem) (v : Val) (ty : CType) :
      EvalExpr S ge e m .RV (.Eval v ty) E0 m (.Eval v ty)
  | eval_var (e : CEnv) (m : Mem) (x : Ident) (ty : CType) :
      EvalExpr S ge e m .LV (.Evar x ty) E0 m (.Evar x ty)
  | eval_field (e : CEnv) (m : Mem) (a : Expr) (t : Trace) (m' : Mem) (a' : Expr)
      (f : Ident) (ty : CType) :
      EvalExpr S ge e m .RV a t m' a' →
      EvalExpr S ge e m .LV (.Efield a f ty) t m' (.Efield a' f ty)
  | eval_valof (e : CEnv) (m : Mem) (a : Expr) (t : Trace) (m' : Mem) (a' : Expr)
      (ty : CType) :
      typeIsVolatile a.typeof = false →
      EvalExpr S ge e m .LV a t m' a' →
      EvalExpr S ge e m .RV (.Evalof a ty) t m' (.Evalof a' ty)
  | eval_valof_volatile (e : CEnv) (m : Mem) (a : Expr) (t1 : Trace) (m' : Mem)
      (a' : Expr) (ty : CType) (b : Block) (ofs : Ptrofs) (bf : Bitfield) (t2 : Trace)
      (v : Val) :
      typeIsVolatile a.typeof = true →
      EvalExpr S ge e m .LV a t1 m' a' →
      EvalSimpleLvalue ge e m' a' b ofs bf →
      DerefLoc ge a.typeof m' b ofs bf t2 v →
      ty = a.typeof →
      EvalExpr S ge e m .RV (.Evalof a ty) (t1 ++ t2) m' (.Eval v ty)
  | eval_deref (e : CEnv) (m : Mem) (a : Expr) (t : Trace) (m' : Mem) (a' : Expr)
      (ty : CType) :
      EvalExpr S ge e m .RV a t m' a' →
      EvalExpr S ge e m .LV (.Ederef a ty) t m' (.Ederef a' ty)
  | eval_addrof (e : CEnv) (m : Mem) (a : Expr) (t : Trace) (m' : Mem) (a' : Expr)
      (ty : CType) :
      EvalExpr S ge e m .LV a t m' a' →
      EvalExpr S ge e m .RV (.Eaddrof a ty) t m' (.Eaddrof a' ty)
  | eval_unop (e : CEnv) (m : Mem) (a : Expr) (t : Trace) (m' : Mem) (a' : Expr)
      (op : UnaryOperation) (ty : CType) :
      EvalExpr S ge e m .RV a t m' a' →
      EvalExpr S ge e m .RV (.Eunop op a ty) t m' (.Eunop op a' ty)
  | eval_binop (e : CEnv) (m : Mem) (a1 : Expr) (t1 : Trace) (m' : Mem) (a1' a2 : Expr)
      (t2 : Trace) (m'' : Mem) (a2' : Expr) (op : BinaryOperation) (ty : CType) :
      EvalExpr S ge e m .RV a1 t1 m' a1' → EvalExpr S ge e m' .RV a2 t2 m'' a2' →
      EvalExpr S ge e m .RV (.Ebinop op a1 a2 ty) (t1 ++ t2) m'' (.Ebinop op a1' a2' ty)
  | eval_cast (e : CEnv) (m : Mem) (a : Expr) (t : Trace) (m' : Mem) (a' : Expr)
      (ty : CType) :
      EvalExpr S ge e m .RV a t m' a' →
      EvalExpr S ge e m .RV (.Ecast a ty) t m' (.Ecast a' ty)
  | eval_seqand_true (e : CEnv) (m : Mem) (a1 a2 : Expr) (ty : CType) (t1 : Trace)
      (m' : Mem) (a1' : Expr) (v1 : Val) (t2 : Trace) (m'' : Mem) (a2' : Expr)
      (v2 v : Val) :
      EvalExpr S ge e m .RV a1 t1 m' a1' → EvalSimpleRvalue ge e m' a1' v1 →
      boolVal v1 a1.typeof m' = some true →
      EvalExpr S ge e m' .RV a2 t2 m'' a2' → EvalSimpleRvalue ge e m'' a2' v2 →
      semCast v2 a2.typeof typeBool m'' = some v →
      EvalExpr S ge e m .RV (.Eseqand a1 a2 ty) (t1 ++ t2) m'' (.Eval v ty)
  | eval_seqand_false (e : CEnv) (m : Mem) (a1 a2 : Expr) (ty : CType) (t1 : Trace)
      (m' : Mem) (a1' : Expr) (v1 : Val) :
      EvalExpr S ge e m .RV a1 t1 m' a1' → EvalSimpleRvalue ge e m' a1' v1 →
      boolVal v1 a1.typeof m' = some false →
      EvalExpr S ge e m .RV (.Eseqand a1 a2 ty) t1 m' (.Eval (.Vint 0) ty)
  | eval_seqor_false (e : CEnv) (m : Mem) (a1 a2 : Expr) (ty : CType) (t1 : Trace)
      (m' : Mem) (a1' : Expr) (v1 : Val) (t2 : Trace) (m'' : Mem) (a2' : Expr)
      (v2 v : Val) :
      EvalExpr S ge e m .RV a1 t1 m' a1' → EvalSimpleRvalue ge e m' a1' v1 →
      boolVal v1 a1.typeof m' = some false →
      EvalExpr S ge e m' .RV a2 t2 m'' a2' → EvalSimpleRvalue ge e m'' a2' v2 →
      semCast v2 a2.typeof typeBool m'' = some v →
      EvalExpr S ge e m .RV (.Eseqor a1 a2 ty) (t1 ++ t2) m'' (.Eval v ty)
  | eval_seqor_true (e : CEnv) (m : Mem) (a1 a2 : Expr) (ty : CType) (t1 : Trace)
      (m' : Mem) (a1' : Expr) (v1 : Val) :
      EvalExpr S ge e m .RV a1 t1 m' a1' → EvalSimpleRvalue ge e m' a1' v1 →
      boolVal v1 a1.typeof m' = some true →
      EvalExpr S ge e m .RV (.Eseqor a1 a2 ty) t1 m' (.Eval (.Vint 1) ty)
  | eval_condition (e : CEnv) (m : Mem) (a1 a2 a3 : Expr) (ty : CType) (t1 : Trace)
      (m' : Mem) (a1' : Expr) (v1 : Val) (t2 : Trace) (m'' : Mem) (a' : Expr) (v' : Val)
      (b : Bool) (v : Val) :
      EvalExpr S ge e m .RV a1 t1 m' a1' → EvalSimpleRvalue ge e m' a1' v1 →
      boolVal v1 a1.typeof m' = some b →
      EvalExpr S ge e m' .RV (if b then a2 else a3) t2 m'' a' →
      EvalSimpleRvalue ge e m'' a' v' →
      semCast v' (if b then a2 else a3).typeof ty m'' = some v →
      EvalExpr S ge e m .RV (.Econdition a1 a2 a3 ty) (t1 ++ t2) m'' (.Eval v ty)
  | eval_sizeof (e : CEnv) (m : Mem) (ty' ty : CType) :
      EvalExpr S ge e m .RV (.Esizeof ty' ty) E0 m (.Esizeof ty' ty)
  | eval_alignof (e : CEnv) (m : Mem) (ty' ty : CType) :
      EvalExpr S ge e m .RV (.Ealignof ty' ty) E0 m (.Ealignof ty' ty)
  | eval_assign (e : CEnv) (m : Mem) (l r : Expr) (ty : CType) (t1 : Trace) (m1 : Mem)
      (l' : Expr) (t2 : Trace) (m2 : Mem) (r' : Expr) (b : Block) (ofs : Ptrofs)
      (bf : Bitfield) (v v1 v' : Val) (t3 : Trace) (m3 : Mem) :
      EvalExpr S ge e m .LV l t1 m1 l' → EvalExpr S ge e m1 .RV r t2 m2 r' →
      EvalSimpleLvalue ge e m2 l' b ofs bf →
      EvalSimpleRvalue ge e m2 r' v →
      semCast v r.typeof l.typeof m2 = some v1 →
      AssignLoc ge l.typeof m2 b ofs bf v1 t3 m3 v' →
      ty = l.typeof →
      EvalExpr S ge e m .RV (.Eassign l r ty) (t1 ++ t2 ++ t3) m3 (.Eval v' ty)
  | eval_assignop (e : CEnv) (m : Mem) (op : BinaryOperation) (l r : Expr)
      (tyres ty : CType) (t1 : Trace) (m1 : Mem) (l' : Expr) (t2 : Trace) (m2 : Mem)
      (r' : Expr) (b : Block) (ofs : Ptrofs) (bf : Bitfield) (v1 v2 v3 v4 v' : Val)
      (t3 t4 : Trace) (m3 : Mem) :
      EvalExpr S ge e m .LV l t1 m1 l' → EvalExpr S ge e m1 .RV r t2 m2 r' →
      EvalSimpleLvalue ge e m2 l' b ofs bf →
      DerefLoc ge l.typeof m2 b ofs bf t3 v1 →
      EvalSimpleRvalue ge e m2 r' v2 →
      semBinaryOperation ge.genvCenv op v1 l.typeof v2 r.typeof m2 = some v3 →
      semCast v3 tyres l.typeof m2 = some v4 →
      AssignLoc ge l.typeof m2 b ofs bf v4 t4 m3 v' →
      ty = l.typeof →
      EvalExpr S ge e m .RV (.Eassignop op l r tyres ty) (t1 ++ t2 ++ t3 ++ t4) m3
        (.Eval v' ty)
  | eval_postincr (e : CEnv) (m : Mem) (id : IncrOrDecr) (l : Expr) (ty : CType)
      (t1 : Trace) (m1 : Mem) (l' : Expr) (b : Block) (ofs : Ptrofs) (bf : Bitfield)
      (v1 v2 v3 v' : Val) (m2 : Mem) (t2 t3 : Trace) :
      EvalExpr S ge e m .LV l t1 m1 l' →
      EvalSimpleLvalue ge e m1 l' b ofs bf →
      DerefLoc ge ty m1 b ofs bf t2 v1 →
      semIncrdecr ge.genvCenv id v1 ty m1 = some v2 →
      semCast v2 (incrdecrType ty) ty m1 = some v3 →
      AssignLoc ge ty m1 b ofs bf v3 t3 m2 v' →
      ty = l.typeof →
      EvalExpr S ge e m .RV (.Epostincr id l ty) (t1 ++ t2 ++ t3) m2 (.Eval v1 ty)
  | eval_comma (e : CEnv) (m : Mem) (r1 r2 : Expr) (ty : CType) (t1 : Trace) (m1 : Mem)
      (r1' : Expr) (v1 : Val) (t2 : Trace) (m2 : Mem) (r2' : Expr) :
      EvalExpr S ge e m .RV r1 t1 m1 r1' →
      EvalSimpleRvalue ge e m1 r1' v1 →
      EvalExpr S ge e m1 .RV r2 t2 m2 r2' →
      ty = r2.typeof →
      EvalExpr S ge e m .RV (.Ecomma r1 r2 ty) (t1 ++ t2) m2 r2'
  | eval_call (e : CEnv) (m : Mem) (rf : Expr) (rargs : Exprlist) (ty : CType)
      (t1 : Trace) (m1 : Mem) (rf' : Expr) (t2 : Trace) (m2 : Mem) (rargs' : Exprlist)
      (vf : Val) (vargs : List Val) (targs : List CType) (tres : CType)
      (cconv : CallingConvention) (fd : CFundefC) (t3 : Trace) (m3 : Mem) (vres : Val) :
      EvalExpr S ge e m .RV rf t1 m1 rf' → EvalExprlist S ge e m1 rargs t2 m2 rargs' →
      EvalSimpleRvalue ge e m2 rf' vf →
      EvalSimpleList ge e m2 rargs' targs vargs →
      classifyFun rf.typeof = .f targs tres cconv →
      Genv.findFunct ge.genvGenv vf = some fd →
      typeOfFundef fd = .Tfunction targs tres cconv →
      EvalFuncall S ge m2 fd vargs t3 m3 vres →
      EvalExpr S ge e m .RV (.Ecall rf rargs ty) (t1 ++ t2 ++ t3) m3 (.Eval vres ty)

/-- CompCert's `eval_exprlist`: left-to-right evaluation of the effectful parts of a list
    of arguments. -/
inductive EvalExprlist (S : ExtSpec) (ge : CGenv) :
    CEnv → Mem → Exprlist → Trace → Mem → Exprlist → Prop where
  | eval_nil (e : CEnv) (m : Mem) :
      EvalExprlist S ge e m .Enil E0 m .Enil
  | eval_cons (e : CEnv) (m : Mem) (a1 : Expr) (al : Exprlist) (t1 : Trace) (m1 : Mem)
      (a1' : Expr) (t2 : Trace) (m2 : Mem) (al' : Exprlist) :
      EvalExpr S ge e m .RV a1 t1 m1 a1' → EvalExprlist S ge e m1 al t2 m2 al' →
      EvalExprlist S ge e m (.Econs a1 al) (t1 ++ t2) m2 (.Econs a1' al')

/-- CompCert's `exec_stmt S ge e m s t m' out`: the statement `s` executes from memory `m`
    to memory `m'` with trace `t` and terminates with outcome `out`. -/
inductive ExecStmt (S : ExtSpec) (ge : CGenv) :
    CEnv → Mem → Statement → Trace → Mem → Outcome → Prop where
  | exec_Sskip (e : CEnv) (m : Mem) :
      ExecStmt S ge e m .Sskip E0 m .normal
  | exec_Sdo (e : CEnv) (m : Mem) (a : Expr) (t : Trace) (m' : Mem) (v : Val) :
      EvalExpression S ge e m a t m' v →
      ExecStmt S ge e m (.Sdo a) t m' .normal
  | exec_Sseq_1 (e : CEnv) (m : Mem) (s1 s2 : Statement) (t1 : Trace) (m1 : Mem)
      (t2 : Trace) (m2 : Mem) (out : Outcome) :
      ExecStmt S ge e m s1 t1 m1 .normal →
      ExecStmt S ge e m1 s2 t2 m2 out →
      ExecStmt S ge e m (.Ssequence s1 s2) (t1 ++ t2) m2 out
  | exec_Sseq_2 (e : CEnv) (m : Mem) (s1 s2 : Statement) (t1 : Trace) (m1 : Mem)
      (out : Outcome) :
      ExecStmt S ge e m s1 t1 m1 out →
      out ≠ .normal →
      ExecStmt S ge e m (.Ssequence s1 s2) t1 m1 out
  | exec_Sifthenelse (e : CEnv) (m : Mem) (a : Expr) (s1 s2 : Statement) (t1 : Trace)
      (m1 : Mem) (v1 : Val) (t2 : Trace) (m2 : Mem) (b : Bool) (out : Outcome) :
      EvalExpression S ge e m a t1 m1 v1 →
      boolVal v1 a.typeof m1 = some b →
      ExecStmt S ge e m1 (if b then s1 else s2) t2 m2 out →
      ExecStmt S ge e m (.Sifthenelse a s1 s2) (t1 ++ t2) m2 out
  | exec_Sreturn_none (e : CEnv) (m : Mem) :
      ExecStmt S ge e m (.Sreturn none) E0 m (.return none)
  | exec_Sreturn_some (e : CEnv) (m : Mem) (a : Expr) (t : Trace) (m' : Mem) (v : Val) :
      EvalExpression S ge e m a t m' v →
      ExecStmt S ge e m (.Sreturn (some a)) t m' (.return (some (v, a.typeof)))
  | exec_Sbreak (e : CEnv) (m : Mem) :
      ExecStmt S ge e m .Sbreak E0 m .break
  | exec_Scontinue (e : CEnv) (m : Mem) :
      ExecStmt S ge e m .Scontinue E0 m .continue
  | exec_Swhile_false (e : CEnv) (m : Mem) (a : Expr) (s : Statement) (t : Trace)
      (m' : Mem) (v : Val) :
      EvalExpression S ge e m a t m' v →
      boolVal v a.typeof m' = some false →
      ExecStmt S ge e m (.Swhile a s) t m' .normal
  | exec_Swhile_stop (e : CEnv) (m : Mem) (a : Expr) (s : Statement) (t1 : Trace)
      (m1 : Mem) (v : Val) (t2 : Trace) (m2 : Mem) (out' out : Outcome) :
      EvalExpression S ge e m a t1 m1 v →
      boolVal v a.typeof m1 = some true →
      ExecStmt S ge e m1 s t2 m2 out' →
      OutBreakOrReturn out' out →
      ExecStmt S ge e m (.Swhile a s) (t1 ++ t2) m2 out
  | exec_Swhile_loop (e : CEnv) (m : Mem) (a : Expr) (s : Statement) (t1 : Trace)
      (m1 : Mem) (v : Val) (t2 : Trace) (m2 : Mem) (out1 : Outcome) (t3 : Trace)
      (m3 : Mem) (out : Outcome) :
      EvalExpression S ge e m a t1 m1 v →
      boolVal v a.typeof m1 = some true →
      ExecStmt S ge e m1 s t2 m2 out1 →
      OutNormalOrContinue out1 →
      ExecStmt S ge e m2 (.Swhile a s) t3 m3 out →
      ExecStmt S ge e m (.Swhile a s) (t1 ++ t2 ++ t3) m3 out
  | exec_Sdowhile_false (e : CEnv) (m : Mem) (s : Statement) (a : Expr) (t1 : Trace)
      (m1 : Mem) (out1 : Outcome) (t2 : Trace) (m2 : Mem) (v : Val) :
      ExecStmt S ge e m s t1 m1 out1 →
      OutNormalOrContinue out1 →
      EvalExpression S ge e m1 a t2 m2 v →
      boolVal v a.typeof m2 = some false →
      ExecStmt S ge e m (.Sdowhile a s) (t1 ++ t2) m2 .normal
  | exec_Sdowhile_stop (e : CEnv) (m : Mem) (s : Statement) (a : Expr) (t : Trace)
      (m1 : Mem) (out1 out : Outcome) :
      ExecStmt S ge e m s t m1 out1 →
      OutBreakOrReturn out1 out →
      ExecStmt S ge e m (.Sdowhile a s) t m1 out
  | exec_Sdowhile_loop (e : CEnv) (m : Mem) (s : Statement) (a : Expr) (t1 : Trace)
      (m1 : Mem) (out1 : Outcome) (t2 : Trace) (m2 : Mem) (v : Val) (t3 : Trace)
      (m3 : Mem) (out : Outcome) :
      ExecStmt S ge e m s t1 m1 out1 →
      OutNormalOrContinue out1 →
      EvalExpression S ge e m1 a t2 m2 v →
      boolVal v a.typeof m2 = some true →
      ExecStmt S ge e m2 (.Sdowhile a s) t3 m3 out →
      ExecStmt S ge e m (.Sdowhile a s) (t1 ++ t2 ++ t3) m3 out
  | exec_Sfor_start (e : CEnv) (m : Mem) (s a1 : Statement) (a2 : Expr) (a3 : Statement)
      (out : Outcome) (m1 m2 : Mem) (t1 t2 : Trace) :
      ExecStmt S ge e m a1 t1 m1 .normal →
      ExecStmt S ge e m1 (.Sfor .Sskip a2 a3 s) t2 m2 out →
      ExecStmt S ge e m (.Sfor a1 a2 a3 s) (t1 ++ t2) m2 out
  | exec_Sfor_false (e : CEnv) (m : Mem) (s : Statement) (a2 : Expr) (a3 : Statement)
      (t : Trace) (m' : Mem) (v : Val) :
      EvalExpression S ge e m a2 t m' v →
      boolVal v a2.typeof m' = some false →
      ExecStmt S ge e m (.Sfor .Sskip a2 a3 s) t m' .normal
  | exec_Sfor_stop (e : CEnv) (m : Mem) (s : Statement) (a2 : Expr) (a3 : Statement)
      (t1 : Trace) (m1 : Mem) (v : Val) (t2 : Trace) (m2 : Mem) (out1 out : Outcome) :
      EvalExpression S ge e m a2 t1 m1 v →
      boolVal v a2.typeof m1 = some true →
      ExecStmt S ge e m1 s t2 m2 out1 →
      OutBreakOrReturn out1 out →
      ExecStmt S ge e m (.Sfor .Sskip a2 a3 s) (t1 ++ t2) m2 out
  | exec_Sfor_loop (e : CEnv) (m : Mem) (s : Statement) (a2 : Expr) (a3 : Statement)
      (t1 : Trace) (m1 : Mem) (v : Val) (t2 : Trace) (m2 : Mem) (out1 : Outcome)
      (t3 : Trace) (m3 : Mem) (t4 : Trace) (m4 : Mem) (out : Outcome) :
      EvalExpression S ge e m a2 t1 m1 v →
      boolVal v a2.typeof m1 = some true →
      ExecStmt S ge e m1 s t2 m2 out1 →
      OutNormalOrContinue out1 →
      ExecStmt S ge e m2 a3 t3 m3 .normal →
      ExecStmt S ge e m3 (.Sfor .Sskip a2 a3 s) t4 m4 out →
      ExecStmt S ge e m (.Sfor .Sskip a2 a3 s) (t1 ++ t2 ++ t3 ++ t4) m4 out
  | exec_Sswitch (e : CEnv) (m : Mem) (a : Expr) (sl : LabeledStatements) (t1 : Trace)
      (m1 : Mem) (v : Val) (n : Int) (t2 : Trace) (m2 : Mem) (out : Outcome) :
      EvalExpression S ge e m a t1 m1 v →
      semSwitchArg v a.typeof = some n →
      ExecStmt S ge e m1 (seqOfLabeledStatement (selectSwitch n sl)) t2 m2 out →
      ExecStmt S ge e m (.Sswitch a sl) (t1 ++ t2) m2 out.switch

/-- CompCert's `eval_funcall S ge m fd args t m' res`: the call of `fd` on `args` returns
    `res`, from memory `m` to memory `m'`, with trace `t`. -/
inductive EvalFuncall (S : ExtSpec) (ge : CGenv) :
    Mem → CFundefC → List Val → Trace → Mem → Val → Prop where
  | eval_funcall_internal (m : Mem) (f : Function) (vargs : List Val) (t : Trace)
      (e : CEnv) (m1 m2 m3 : Mem) (out : Outcome) (vres : Val) (m4 : Mem) :
      ListNorepet (varNames f.fnParams ++ varNames f.fnVars) →
      AllocVariables ge emptyEnv m (f.fnParams ++ f.fnVars) e m1 →
      BindParameters ge e m1 f.fnParams vargs m2 →
      ExecStmt S ge e m2 f.fnBody t m3 out →
      OutcomeResultValue out f.fnReturn vres m3 →
      Mem.freeList m3 (blocksOfEnv ge e) = some m4 →
      EvalFuncall S ge m (.Internal f) vargs t m4 vres
  | eval_funcall_external (m : Mem) (ef : ExternalFunction) (targs : List CType)
      (tres : CType) (cconv : CallingConvention) (vargs : List Val) (t : Trace)
      (vres : Val) (m' : Mem) :
      externalCall S ef ge vargs m t vres m' →
      EvalFuncall S ge m (.External ef targs tres cconv) vargs t m' vres

end

/-! ## Whole programs -/

/-- CompCert's `bigstep_program_terminates p t r`: the `main` function of `p`, called in the
    initial memory, terminates by big-step evaluation with trace `t` and returns `r`.
    The premises are exactly those of the port's `InitialState`, plus the big-step call. -/
inductive ProgramTerminates (S : ExtSpec) (p : CsyntaxProgram) : Trace → I32 → Prop where
  | intro (b : Block) (f : CFundefC) (m0 m1 : Mem) (t : Trace) (r : I32) :
      Genv.initMem p.toProgram = some m0 →
      Genv.findSymbol (globalenvC p).genvGenv p.progMain = some b →
      Genv.findFunctPtr (globalenvC p).genvGenv b = some f →
      typeOfFundef f = .Tfunction [] typeInt32s ccDefault →
      EvalFuncall S (globalenvC p) m0 f [] t m1 (.Vint r) →
      ProgramTerminates S p t r

end Bigstep
end CsemDirect
end SafeCompCert
