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
import CompCert.Cfrontend.CsemRel
import CompCert.Common.Smallstep

/-!
# Port of the deterministic evaluation strategy from `cfrontend/Cstrategy.v`

CompCert C deliberately leaves the order of evaluation of effectful
subexpressions unspecified.  This module defines the particular strategy used
by the compiler: effectful subexpressions are reduced left-to-right and
innermost-first; the remaining simple expression is evaluated in one big step.

The whole-program simulation through `Smallstep` is intentionally kept out of
this first layer.  Everything below is local to expressions and states and can
therefore be used independently of the generic small-step library.
-/

namespace CompCert
namespace Cstrategy

/-! ## Simple expressions -/

mutual

/-- CompCert's `Cstrategy.simple`. -/
def Simple : Expr → Bool
  | .Eloc _ _ _ _ | .Evar _ _ | .Eval _ _ | .Esizeof _ _ | .Ealignof _ _ => true
  | .Ederef r _ | .Efield r _ _ | .Eaddrof r _ | .Eunop _ r _ | .Ecast r _ => Simple r
  | .Evalof l _ => Simple l && !typeIsVolatile l.typeof
  | .Ebinop _ r1 r2 _ => Simple r1 && Simple r2
  | .Ecall _ _ _ | .Ebuiltin _ _ _ _ | .Eseqand _ _ _ | .Eseqor _ _ _
  | .Econdition _ _ _ _ | .Eassign _ _ _ | .Eassignop _ _ _ _ _
  | .Epostincr _ _ _ | .Ecomma _ _ _ | .Eparen _ _ _ => false

/-- CompCert's `Cstrategy.simplelist`. -/
def SimpleList : Exprlist → Bool
  | .Enil => true
  | .Econs r rl => Simple r && SimpleList rl

end

/-! ## Big-step evaluation of simple expressions -/

mutual

/-- CompCert's `eval_simple_lvalue`. -/
inductive EvalSimpleLvalue (ge : CGenv) (e : CEnv) (m : Mem) :
    Expr → Block → Ptrofs → Bitfield → Prop where
  | esl_loc (b : Block) (ofs : Ptrofs) (ty : CType) (bf : Bitfield) :
      EvalSimpleLvalue ge e m (.Eloc b ofs bf ty) b ofs bf
  | esl_var_local (x : Ident) (ty : CType) (b : Block) :
      e.get x = some (b, ty) →
      EvalSimpleLvalue ge e m (.Evar x ty) b Ptrofs.zero .Full
  | esl_var_global (x : Ident) (ty : CType) (b : Block) :
      e.get x = none →
      Genv.findSymbol ge.genvGenv x = some b →
      EvalSimpleLvalue ge e m (.Evar x ty) b Ptrofs.zero .Full
  | esl_deref (r : Expr) (ty : CType) (b : Block) (ofs : Ptrofs) :
      EvalSimpleRvalue ge e m r (.Vptr b ofs) →
      EvalSimpleLvalue ge e m (.Ederef r ty) b ofs .Full
  | esl_field_struct (r : Expr) (f : Ident) (ty : CType) (b : Block) (ofs : Ptrofs)
      (id : Ident) (co : Composite) (a : Attr) (delta : Int) (bf : Bitfield) :
      EvalSimpleRvalue ge e m r (.Vptr b ofs) →
      r.typeof = .Tstruct id a →
      ge.genvCenv.get id = some co →
      fieldOffset ge.genvCenv f co.coMembers = .OK (delta, bf) →
      EvalSimpleLvalue ge e m (.Efield r f ty) b
        (Ptrofs.add ofs (Ptrofs.repr delta)) bf
  | esl_field_union (r : Expr) (f : Ident) (ty : CType) (b : Block) (ofs : Ptrofs)
      (id : Ident) (co : Composite) (a : Attr) (delta : Int) (bf : Bitfield) :
      EvalSimpleRvalue ge e m r (.Vptr b ofs) →
      r.typeof = .Tunion id a →
      unionFieldOffset ge.genvCenv f co.coMembers = .OK (delta, bf) →
      ge.genvCenv.get id = some co →
      EvalSimpleLvalue ge e m (.Efield r f ty) b
        (Ptrofs.add ofs (Ptrofs.repr delta)) bf

/-- CompCert's `eval_simple_rvalue`. -/
inductive EvalSimpleRvalue (ge : CGenv) (e : CEnv) (m : Mem) : Expr → Val → Prop where
  | esr_val (v : Val) (ty : CType) :
      EvalSimpleRvalue ge e m (.Eval v ty) v
  | esr_rvalof (b : Block) (ofs : Ptrofs) (bf : Bitfield) (l : Expr) (ty : CType) (v : Val) :
      EvalSimpleLvalue ge e m l b ofs bf →
      ty = l.typeof → typeIsVolatile ty = false →
      DerefLoc ge ty m b ofs bf E0 v →
      EvalSimpleRvalue ge e m (.Evalof l ty) v
  | esr_addrof (b : Block) (ofs : Ptrofs) (l : Expr) (ty : CType) :
      EvalSimpleLvalue ge e m l b ofs .Full →
      EvalSimpleRvalue ge e m (.Eaddrof l ty) (.Vptr b ofs)
  | esr_unop (op : UnaryOperation) (r : Expr) (ty : CType) (v1 v : Val) :
      EvalSimpleRvalue ge e m r v1 →
      semUnaryOperation op v1 r.typeof m = some v →
      EvalSimpleRvalue ge e m (.Eunop op r ty) v
  | esr_binop (op : BinaryOperation) (r1 r2 : Expr) (ty : CType) (v1 v2 v : Val) :
      EvalSimpleRvalue ge e m r1 v1 → EvalSimpleRvalue ge e m r2 v2 →
      semBinaryOperation ge.genvCenv op v1 r1.typeof v2 r2.typeof m = some v →
      EvalSimpleRvalue ge e m (.Ebinop op r1 r2 ty) v
  | esr_cast (ty : CType) (r : Expr) (v1 v : Val) :
      EvalSimpleRvalue ge e m r v1 →
      semCast v1 r.typeof ty m = some v →
      EvalSimpleRvalue ge e m (.Ecast r ty) v
  | esr_sizeof (ty1 ty : CType) :
      EvalSimpleRvalue ge e m (.Esizeof ty1 ty)
        (.Vptrofs (Ptrofs.repr (sizeof ge.genvCenv ty1)))
  | esr_alignof (ty1 ty : CType) :
      EvalSimpleRvalue ge e m (.Ealignof ty1 ty)
        (.Vptrofs (Ptrofs.repr (alignof ge.genvCenv ty1)))

end

/-- CompCert's `eval_simple_list`. -/
inductive EvalSimpleList (ge : CGenv) (e : CEnv) (m : Mem) :
    Exprlist → List CType → List Val → Prop where
  | esrl_nil : EvalSimpleList ge e m .Enil [] []
  | esrl_cons (r : Expr) (rl : Exprlist) (ty : CType) (tyl : List CType)
      (v vlHead : Val) (vl : List Val) :
      EvalSimpleRvalue ge e m r vlHead →
      semCast vlHead r.typeof ty m = some v →
      EvalSimpleList ge e m rl tyl vl →
      EvalSimpleList ge e m (.Econs r rl) (ty :: tyl) (v :: vl)

mutual

theorem EvalSimpleLvalue.isSimple {ge : CGenv} {e : CEnv} {m : Mem}
    {a : Expr} {b : Block} {ofs : Ptrofs} {bf : Bitfield}
    (h : EvalSimpleLvalue ge e m a b ofs bf) : Simple a = true := by
  induction h using EvalSimpleLvalue.rec
    (motive_2 := fun a _ _ => Simple a = true) <;> simp_all [Simple]

theorem EvalSimpleRvalue.isSimple {ge : CGenv} {e : CEnv} {m : Mem}
    {a : Expr} {v : Val} (h : EvalSimpleRvalue ge e m a v) : Simple a = true := by
  induction h using EvalSimpleRvalue.rec
    (motive_1 := fun a _ _ _ _ => Simple a = true) <;> simp_all [Simple]

end

theorem EvalSimpleList.isSimpleList {ge : CGenv} {e : CEnv} {m : Mem}
    {rl : Exprlist} {tys : List CType} {vs : List Val}
    (h : EvalSimpleList ge e m rl tys vs) : SimpleList rl = true := by
  induction h with
  | esrl_nil => rfl
  | esrl_cons _ _ _ _ _ _ _ hr _ _ ih =>
      simp [SimpleList, hr.isSimple, ih]

/-! ## Left reduction contexts -/

mutual

/-- Contexts implementing left-to-right evaluation. -/
inductive Leftcontext : Kind → Kind → (Expr → Expr) → Prop where
  | lctx_top (k : Kind) : Leftcontext k k (fun x => x)
  | lctx_deref (k : Kind) (C : Expr → Expr) (ty : CType) :
      Leftcontext k .RV C → Leftcontext k .LV (fun x => .Ederef (C x) ty)
  | lctx_field (k : Kind) (C : Expr → Expr) (f : Ident) (ty : CType) :
      Leftcontext k .RV C → Leftcontext k .LV (fun x => .Efield (C x) f ty)
  | lctx_rvalof (k : Kind) (C : Expr → Expr) (ty : CType) :
      Leftcontext k .LV C → Leftcontext k .RV (fun x => .Evalof (C x) ty)
  | lctx_addrof (k : Kind) (C : Expr → Expr) (ty : CType) :
      Leftcontext k .LV C → Leftcontext k .RV (fun x => .Eaddrof (C x) ty)
  | lctx_unop (k : Kind) (C : Expr → Expr) (op : UnaryOperation) (ty : CType) :
      Leftcontext k .RV C → Leftcontext k .RV (fun x => .Eunop op (C x) ty)
  | lctx_binop_left (k : Kind) (C : Expr → Expr) (op : BinaryOperation) (e2 : Expr)
      (ty : CType) :
      Leftcontext k .RV C → Leftcontext k .RV (fun x => .Ebinop op (C x) e2 ty)
  | lctx_binop_right (k : Kind) (C : Expr → Expr) (op : BinaryOperation) (e1 : Expr)
      (ty : CType) :
      Simple e1 = true → Leftcontext k .RV C →
      Leftcontext k .RV (fun x => .Ebinop op e1 (C x) ty)
  | lctx_cast (k : Kind) (C : Expr → Expr) (ty : CType) :
      Leftcontext k .RV C → Leftcontext k .RV (fun x => .Ecast (C x) ty)
  | lctx_seqand (k : Kind) (C : Expr → Expr) (r2 : Expr) (ty : CType) :
      Leftcontext k .RV C → Leftcontext k .RV (fun x => .Eseqand (C x) r2 ty)
  | lctx_seqor (k : Kind) (C : Expr → Expr) (r2 : Expr) (ty : CType) :
      Leftcontext k .RV C → Leftcontext k .RV (fun x => .Eseqor (C x) r2 ty)
  | lctx_condition (k : Kind) (C : Expr → Expr) (r2 r3 : Expr) (ty : CType) :
      Leftcontext k .RV C → Leftcontext k .RV (fun x => .Econdition (C x) r2 r3 ty)
  | lctx_assign_left (k : Kind) (C : Expr → Expr) (e2 : Expr) (ty : CType) :
      Leftcontext k .LV C → Leftcontext k .RV (fun x => .Eassign (C x) e2 ty)
  | lctx_assign_right (k : Kind) (C : Expr → Expr) (e1 : Expr) (ty : CType) :
      Simple e1 = true → Leftcontext k .RV C →
      Leftcontext k .RV (fun x => .Eassign e1 (C x) ty)
  | lctx_assignop_left (k : Kind) (C : Expr → Expr) (op : BinaryOperation) (e2 : Expr)
      (tyres ty : CType) :
      Leftcontext k .LV C → Leftcontext k .RV (fun x => .Eassignop op (C x) e2 tyres ty)
  | lctx_assignop_right (k : Kind) (C : Expr → Expr) (op : BinaryOperation) (e1 : Expr)
      (tyres ty : CType) :
      Simple e1 = true → Leftcontext k .RV C →
      Leftcontext k .RV (fun x => .Eassignop op e1 (C x) tyres ty)
  | lctx_postincr (k : Kind) (C : Expr → Expr) (id : IncrOrDecr) (ty : CType) :
      Leftcontext k .LV C → Leftcontext k .RV (fun x => .Epostincr id (C x) ty)
  | lctx_call_left (k : Kind) (C : Expr → Expr) (el : Exprlist) (ty : CType) :
      Leftcontext k .RV C → Leftcontext k .RV (fun x => .Ecall (C x) el ty)
  | lctx_call_right (k : Kind) (C : Expr → Exprlist) (e1 : Expr) (ty : CType) :
      Simple e1 = true → Leftcontextlist k C →
      Leftcontext k .RV (fun x => .Ecall e1 (C x) ty)
  | lctx_builtin (k : Kind) (C : Expr → Exprlist) (ef : ExternalFunction)
      (tyargs : List CType) (ty : CType) :
      Leftcontextlist k C →
      Leftcontext k .RV (fun x => .Ebuiltin ef tyargs (C x) ty)
  | lctx_comma (k : Kind) (C : Expr → Expr) (e2 : Expr) (ty : CType) :
      Leftcontext k .RV C → Leftcontext k .RV (fun x => .Ecomma (C x) e2 ty)
  | lctx_paren (k : Kind) (C : Expr → Expr) (tycast ty : CType) :
      Leftcontext k .RV C → Leftcontext k .RV (fun x => .Eparen (C x) tycast ty)

/-- Left-to-right contexts inside argument lists. -/
inductive Leftcontextlist : Kind → (Expr → Exprlist) → Prop where
  | lctx_list_head (k : Kind) (C : Expr → Expr) (el : Exprlist) :
      Leftcontext k .RV C → Leftcontextlist k (fun x => .Econs (C x) el)
  | lctx_list_tail (k : Kind) (C : Expr → Exprlist) (e1 : Expr) :
      Simple e1 = true → Leftcontextlist k C →
      Leftcontextlist k (fun x => .Econs e1 (C x))

end

mutual

/-- A strategy context is in particular a general `Csem` reduction context. -/
theorem Leftcontext.toContext {k1 k2 : Kind} {C : Expr → Expr}
    (h : Leftcontext k1 k2 C) : Context k1 k2 C := by
  induction h using Leftcontext.rec
    (motive_2 := fun C _ => Contextlist k1 C) <;> constructor <;> assumption

/-- Likewise for argument-list contexts. -/
theorem Leftcontextlist.toContextlist {k : Kind} {C : Expr → Exprlist}
    (h : Leftcontextlist k C) : Contextlist k C := by
  induction h using Leftcontextlist.rec
    (motive_1 := fun k2 C _ => Context k k2 C) <;> constructor <;> assumption

end

/-! ## Composition of reduction contexts -/

mutual

theorem Context.compose {k2 k3 : Kind} {C2 : Expr → Expr}
    (h2 : Context k2 k3 C2) : ∀ {k1 : Kind} {C1 : Expr → Expr},
    Context k1 k2 C1 → Context k1 k3 (fun x => C2 (C1 x)) := by
  induction h2 using Context.rec
    (motive_2 := fun C2 _ => ∀ {k1 : Kind} {C1 : Expr → Expr},
      Context k1 k2 C1 → Contextlist k1 (fun x => C2 (C1 x))) with
  | ctx_top => intro _ _ h1; simpa using h1
  | ctx_deref C ty _ ih => intro _ _ h1; exact .ctx_deref _ _ _ (ih h1)
  | ctx_field C f ty _ ih => intro _ _ h1; exact .ctx_field _ _ _ _ (ih h1)
  | ctx_rvalof C ty _ ih => intro _ _ h1; exact .ctx_rvalof _ _ _ (ih h1)
  | ctx_addrof C ty _ ih => intro _ _ h1; exact .ctx_addrof _ _ _ (ih h1)
  | ctx_unop C op ty _ ih => intro _ _ h1; exact .ctx_unop _ _ _ _ (ih h1)
  | ctx_binop_left C op e2 ty _ ih =>
      intro _ _ h1; exact .ctx_binop_left _ _ _ _ _ (ih h1)
  | ctx_binop_right C op e1 ty _ ih =>
      intro _ _ h1; exact .ctx_binop_right _ _ _ _ _ (ih h1)
  | ctx_cast C ty _ ih => intro _ _ h1; exact .ctx_cast _ _ _ (ih h1)
  | ctx_seqand C r2 ty _ ih => intro _ _ h1; exact .ctx_seqand _ _ _ _ (ih h1)
  | ctx_seqor C r2 ty _ ih => intro _ _ h1; exact .ctx_seqor _ _ _ _ (ih h1)
  | ctx_condition C r2 r3 ty _ ih =>
      intro _ _ h1; exact .ctx_condition _ _ _ _ _ (ih h1)
  | ctx_assign_left C e2 ty _ ih =>
      intro _ _ h1; exact .ctx_assign_left _ _ _ _ (ih h1)
  | ctx_assign_right C e1 ty _ ih =>
      intro _ _ h1; exact .ctx_assign_right _ _ _ _ (ih h1)
  | ctx_assignop_left C op e2 tyres ty _ ih =>
      intro _ _ h1; exact .ctx_assignop_left _ _ _ _ _ _ (ih h1)
  | ctx_assignop_right C op e1 tyres ty _ ih =>
      intro _ _ h1; exact .ctx_assignop_right _ _ _ _ _ _ (ih h1)
  | ctx_postincr C id ty _ ih =>
      intro _ _ h1; exact .ctx_postincr _ _ _ _ (ih h1)
  | ctx_call_left C el ty _ ih =>
      intro _ _ h1; exact .ctx_call_left _ _ _ _ (ih h1)
  | ctx_call_right C e1 ty _ ih =>
      intro _ _ h1; exact .ctx_call_right _ _ _ _ (ih h1)
  | ctx_builtin C ef tyargs ty _ ih =>
      intro _ _ h1; exact .ctx_builtin _ _ _ _ _ (ih h1)
  | ctx_comma C e2 ty _ ih => intro _ _ h1; exact .ctx_comma _ _ _ _ (ih h1)
  | ctx_paren C tycast ty _ ih =>
      intro _ _ h1; exact .ctx_paren _ _ _ _ (ih h1)
  | ctx_list_head C el _ ih =>
      exact .ctx_list_head _ _ _ (ih (by assumption))
  | ctx_list_tail C e1 _ ih =>
      exact .ctx_list_tail _ _ _ (ih (by assumption))

theorem Contextlist.compose {k2 : Kind} {C2 : Expr → Exprlist}
    (h2 : Contextlist k2 C2) : ∀ {k1 : Kind} {C1 : Expr → Expr},
    Context k1 k2 C1 → Contextlist k1 (fun x => C2 (C1 x)) := by
  induction h2 using Contextlist.rec
    (motive_1 := fun k3 C2 _ => ∀ {k1 : Kind} {C1 : Expr → Expr},
      Context k1 k2 C1 → Context k1 k3 (fun x => C2 (C1 x))) with
  | ctx_top => simpa using (by assumption : Context _ _ _)
  | ctx_deref C ty _ ih => exact .ctx_deref _ _ _ (ih (by assumption))
  | ctx_field C f ty _ ih => exact .ctx_field _ _ _ _ (ih (by assumption))
  | ctx_rvalof C ty _ ih => exact .ctx_rvalof _ _ _ (ih (by assumption))
  | ctx_addrof C ty _ ih => exact .ctx_addrof _ _ _ (ih (by assumption))
  | ctx_unop C op ty _ ih => exact .ctx_unop _ _ _ _ (ih (by assumption))
  | ctx_binop_left C op e2 ty _ ih =>
      exact .ctx_binop_left _ _ _ _ _ (ih (by assumption))
  | ctx_binop_right C op e1 ty _ ih =>
      exact .ctx_binop_right _ _ _ _ _ (ih (by assumption))
  | ctx_cast C ty _ ih => exact .ctx_cast _ _ _ (ih (by assumption))
  | ctx_seqand C r2 ty _ ih => exact .ctx_seqand _ _ _ _ (ih (by assumption))
  | ctx_seqor C r2 ty _ ih => exact .ctx_seqor _ _ _ _ (ih (by assumption))
  | ctx_condition C r2 r3 ty _ ih =>
      exact .ctx_condition _ _ _ _ _ (ih (by assumption))
  | ctx_assign_left C e2 ty _ ih =>
      exact .ctx_assign_left _ _ _ _ (ih (by assumption))
  | ctx_assign_right C e1 ty _ ih =>
      exact .ctx_assign_right _ _ _ _ (ih (by assumption))
  | ctx_assignop_left C op e2 tyres ty _ ih =>
      exact .ctx_assignop_left _ _ _ _ _ _ (ih (by assumption))
  | ctx_assignop_right C op e1 tyres ty _ ih =>
      exact .ctx_assignop_right _ _ _ _ _ _ (ih (by assumption))
  | ctx_postincr C id ty _ ih =>
      exact .ctx_postincr _ _ _ _ (ih (by assumption))
  | ctx_call_left C el ty _ ih =>
      exact .ctx_call_left _ _ _ _ (ih (by assumption))
  | ctx_call_right C e1 ty _ ih =>
      exact .ctx_call_right _ _ _ _ (ih (by assumption))
  | ctx_builtin C ef tyargs ty _ ih =>
      exact .ctx_builtin _ _ _ _ _ (ih (by assumption))
  | ctx_comma C e2 ty _ ih => exact .ctx_comma _ _ _ _ (ih (by assumption))
  | ctx_paren C tycast ty _ ih =>
      exact .ctx_paren _ _ _ _ (ih (by assumption))
  | ctx_list_head C el _ ih =>
      intro _ _ h1; exact .ctx_list_head _ _ _ (ih h1)
  | ctx_list_tail C e1 _ ih =>
      intro _ _ h1; exact .ctx_list_tail _ _ _ (ih h1)

end

private theorem star_lred {S : ExtSpec} {ge : CGenv} {f : Function}
    {a a' : Expr} {k : Cont} {e : CEnv} {m m' : Mem} {C : Expr → Expr}
    (hr : Lred ge e a m a' m') (hC : Context .LV .RV C) :
    Smallstep.Star (CompCert.Step S ge) (.ExprState f (C a) k e m) E0
      (.ExprState f (C a') k e m') :=
  Smallstep.Star.one (.inl (.step_lred C f a k e m a' m' hr hC))

private theorem star_rred {S : ExtSpec} {ge : CGenv} {f : Function}
    {a a' : Expr} {k : Cont} {e : CEnv} {m m' : Mem} {t : Trace}
    {C : Expr → Expr} (hr : Rred S ge a m t a' m') (hC : Context .RV .RV C) :
    Smallstep.Star (CompCert.Step S ge) (.ExprState f (C a) k e m) t
      (.ExprState f (C a') k e m') :=
  Smallstep.Star.one (.inl (.step_rred C f a k e m t a' m' hr hC))

theorem EvalSimpleRvalue.steps {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} {a : Expr} {v : Val}
    (h : EvalSimpleRvalue ge e m a v) : ∀ (C : Expr → Expr),
    Context .RV .RV C →
    Smallstep.Star (CompCert.Step S ge) (.ExprState f (C a) k e m) E0
      (.ExprState f (C (.Eval v a.typeof)) k e m) := by
  induction h using EvalSimpleRvalue.rec
    (motive_1 := fun a b ofs bf _ => ∀ (C : Expr → Expr),
      Context .LV .RV C →
      Smallstep.Star (CompCert.Step S ge) (.ExprState f (C a) k e m) E0
        (.ExprState f (C (.Eloc b ofs bf a.typeof)) k e m)) with
  | esr_val => intro C hC; exact Smallstep.Star.refl _
  | esr_rvalof b ofs bf l ty v hL hty _ hderef ih =>
      intro C hC
      subst ty
      have hctx : Context .LV .RV (fun x => C (.Evalof x l.typeof)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_rvalof .LV (fun x => x) l.typeof (.ctx_top .LV))
      have hsteps := ih _ hctx
      have hlast : Smallstep.Star (CompCert.Step S ge)
          (.ExprState f (C (.Evalof (.Eloc b ofs bf l.typeof) l.typeof)) k e m) E0
          (.ExprState f (C (.Eval v l.typeof)) k e m) :=
        star_rred (.red_rvalof b ofs bf l.typeof m E0 v hderef) hC
      change Smallstep.Star (CompCert.Step S ge) _ E0
        (.ExprState f (C (.Eval v l.typeof)) k e m)
      simpa [E0] using hsteps.trans hlast
  | esr_addrof b ofs l ty hL ih =>
      intro C hC
      have hctx : Context .LV .RV (fun x => C (.Eaddrof x ty)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_addrof .LV (fun x => x) ty (.ctx_top .LV))
      have hsteps := ih _ hctx
      have hlast : Smallstep.Star (CompCert.Step S ge)
          (.ExprState f (C (.Eaddrof (.Eloc b ofs .Full l.typeof) ty)) k e m) E0
          (.ExprState f (C (.Eval (.Vptr b ofs) ty)) k e m) :=
        star_rred (.red_addrof b ofs l.typeof ty m) hC
      simpa [Expr.typeof, E0] using hsteps.trans hlast
  | esr_unop op r ty v1 v _ hop ih =>
      intro C hC
      have hctx : Context .RV .RV (fun x => C (.Eunop op x ty)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_unop .RV (fun x => x) op ty (.ctx_top .RV))
      have hsteps := ih _ hctx
      have hlast : Smallstep.Star (CompCert.Step S ge)
          (.ExprState f (C (.Eunop op (.Eval v1 r.typeof) ty)) k e m) E0
          (.ExprState f (C (.Eval v ty)) k e m) :=
        star_rred (.red_unop op v1 r.typeof ty m v hop) hC
      change Smallstep.Star (CompCert.Step S ge) _ E0
        (.ExprState f (C (.Eval v ty)) k e m)
      simpa [E0] using hsteps.trans hlast
  | esr_binop op r1 r2 ty v1 v2 v _ _ hop ih1 ih2 =>
      intro C hC
      have hc1 : Context .RV .RV (fun x => C (.Ebinop op x r2 ty)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_binop_left .RV (fun x => x) op r2 ty (.ctx_top .RV))
      have hs1 := ih1 _ hc1
      have hc2 : Context .RV .RV
          (fun x => C (.Ebinop op (.Eval v1 r1.typeof) x ty)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_binop_right .RV (fun x => x) op (.Eval v1 r1.typeof) ty
          (.ctx_top .RV))
      have hs2 := ih2 _ hc2
      have hs3 : Smallstep.Star (CompCert.Step S ge)
          (.ExprState f (C (.Ebinop op (.Eval v1 r1.typeof) (.Eval v2 r2.typeof) ty)) k e m)
            E0 (.ExprState f (C (.Eval v ty)) k e m) :=
        star_rred (.red_binop op v1 r1.typeof v2 r2.typeof ty m v hop) hC
      change Smallstep.Star (CompCert.Step S ge) _ E0
        (.ExprState f (C (.Eval v ty)) k e m)
      simpa [E0, List.append_assoc] using hs1.trans (hs2.trans hs3)
  | esr_cast ty r v1 v _ hcast ih =>
      intro C hC
      have hctx : Context .RV .RV (fun x => C (.Ecast x ty)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_cast .RV (fun x => x) ty (.ctx_top .RV))
      have hsteps := ih _ hctx
      have hlast : Smallstep.Star (CompCert.Step S ge)
          (.ExprState f (C (.Ecast (.Eval v1 r.typeof) ty)) k e m) E0
          (.ExprState f (C (.Eval v ty)) k e m) :=
        star_rred (.red_cast ty v1 r.typeof m v hcast) hC
      change Smallstep.Star (CompCert.Step S ge) _ E0
        (.ExprState f (C (.Eval v ty)) k e m)
      simpa [E0] using hsteps.trans hlast
  | esr_sizeof ty1 ty =>
      intro C hC
      exact star_rred (.red_sizeof ty1 ty m) hC
  | esr_alignof ty1 ty =>
      intro C hC
      exact star_rred (.red_alignof ty1 ty m) hC
  | esl_loc => exact Smallstep.Star.refl _
  | esl_var_local x ty b hget =>
      exact star_lred (.red_var_local x ty m b hget) (by assumption)
  | esl_var_global x ty b hnone hfind =>
      exact star_lred (.red_var_global x ty m b hnone hfind) (by assumption)
  | esl_deref r ty b ofs _ ih =>
      rename_i C hC
      have hctx : Context .RV .RV (fun x => C (.Ederef x ty)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV))
      have hsteps := ih _ hctx
      have hlast : Smallstep.Star (CompCert.Step S ge)
          (.ExprState f (C (.Ederef (.Eval (.Vptr b ofs) r.typeof) ty)) k e m) E0
          (.ExprState f (C (.Eloc b ofs .Full ty)) k e m) :=
        star_lred (.red_deref b ofs r.typeof ty m) hC
      simpa [Expr.typeof, E0] using hsteps.trans hlast
  | esl_field_struct r fld ty b ofs id co attr delta bf _ hty hco hoff ih =>
      rename_i C hC
      have hctx : Context .RV .RV (fun x => C (.Efield x fld ty)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
      have hsteps := ih _ hctx
      rw [hty] at hsteps
      have hlast : Smallstep.Star (CompCert.Step S ge)
          (.ExprState f (C (.Efield (.Eval (.Vptr b ofs) (.Tstruct id attr)) fld ty)) k e m)
            E0 (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m) :=
        star_lred (.red_field_struct b ofs id co attr fld ty m delta bf hco hoff) hC
      change Smallstep.Star (CompCert.Step S ge) _ E0
        (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m)
      simpa [E0] using hsteps.trans hlast
  | esl_field_union r fld ty b ofs id co attr delta bf _ hty hoff hco ih =>
      rename_i C hC
      have hctx : Context .RV .RV (fun x => C (.Efield x fld ty)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
      have hsteps := ih _ hctx
      rw [hty] at hsteps
      have hlast : Smallstep.Star (CompCert.Step S ge)
          (.ExprState f (C (.Efield (.Eval (.Vptr b ofs) (.Tunion id attr)) fld ty)) k e m)
            E0 (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m) :=
        star_lred (.red_field_union b ofs id co attr fld ty m delta bf hco hoff) hC
      change Smallstep.Star (CompCert.Step S ge) _ E0
        (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m)
      simpa [E0] using hsteps.trans hlast

theorem EvalSimpleLvalue.steps {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} {a : Expr} {b : Block} {ofs : Ptrofs}
    {bf : Bitfield} (h : EvalSimpleLvalue ge e m a b ofs bf) (C : Expr → Expr)
    (hC : Context .LV .RV C) :
    Smallstep.Star (CompCert.Step S ge) (.ExprState f (C a) k e m) E0
      (.ExprState f (C (.Eloc b ofs bf a.typeof)) k e m) := by
  cases h with
  | esl_loc => exact Smallstep.Star.refl _
  | esl_var_local x ty b hget =>
      exact star_lred (.red_var_local x ty m b hget) hC
  | esl_var_global x ty b hnone hfind =>
      exact star_lred (.red_var_global x ty m b hnone hfind) hC
  | esl_deref r ty b ofs hr =>
      have hctx : Context .RV .RV (fun x => C (.Ederef x ty)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV))
      have hsteps := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) hr _ hctx
      have hlast : Smallstep.Star (CompCert.Step S ge)
          (.ExprState f (C (.Ederef (.Eval (.Vptr b ofs) r.typeof) ty)) k e m) E0
          (.ExprState f (C (.Eloc b ofs .Full ty)) k e m) :=
        star_lred (.red_deref b ofs r.typeof ty m) hC
      change Smallstep.Star (CompCert.Step S ge) _ E0
        (.ExprState f (C (.Eloc b ofs .Full ty)) k e m)
      simpa [E0] using hsteps.trans hlast
  | esl_field_struct r fld ty b ofs id co attr delta bf hr hty hco hoff =>
      have hctx : Context .RV .RV (fun x => C (.Efield x fld ty)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
      have hsteps := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) hr _ hctx
      rw [hty] at hsteps
      have hlast : Smallstep.Star (CompCert.Step S ge)
          (.ExprState f (C (.Efield (.Eval (.Vptr b ofs) (.Tstruct id attr)) fld ty)) k e m)
            E0 (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m) :=
        star_lred (.red_field_struct b ofs id co attr fld ty m delta bf hco hoff) hC
      change Smallstep.Star (CompCert.Step S ge) _ E0
        (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m)
      simpa [E0] using hsteps.trans hlast
  | esl_field_union r fld ty b ofs id co attr delta bf hr hty hoff hco =>
      have hctx : Context .RV .RV (fun x => C (.Efield x fld ty)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_field .RV (fun x => x) fld ty (.ctx_top .RV))
      have hsteps := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) hr _ hctx
      rw [hty] at hsteps
      have hlast : Smallstep.Star (CompCert.Step S ge)
          (.ExprState f (C (.Efield (.Eval (.Vptr b ofs) (.Tunion id attr)) fld ty)) k e m)
            E0 (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m) :=
        star_lred (.red_field_union b ofs id co attr fld ty m delta bf hco hoff) hC
      change Smallstep.Star (CompCert.Step S ge) _ E0
        (.ExprState f (C (.Eloc b (Ptrofs.add ofs (Ptrofs.repr delta)) bf ty)) k e m)
      simpa [E0] using hsteps.trans hlast

/-! ## Evaluation of lists of simple arguments -/

def RvalList : List Val → Exprlist → Exprlist
  | v :: vl, .Econs r rl => .Econs (.Eval v r.typeof) (RvalList vl rl)
  | _, _ => .Enil

inductive EvalSimpleListRaw (ge : CGenv) (e : CEnv) (m : Mem) :
    Exprlist → List Val → Prop where
  | nil : EvalSimpleListRaw ge e m .Enil []
  | cons (r : Expr) (rl : Exprlist) (v : Val) (vl : List Val) :
      EvalSimpleRvalue ge e m r v → EvalSimpleListRaw ge e m rl vl →
      EvalSimpleListRaw ge e m (.Econs r rl) (v :: vl)

theorem EvalSimpleList.toRaw {ge : CGenv} {e : CEnv} {m : Mem}
    {rl : Exprlist} {tys : List CType} {vs : List Val}
    (h : EvalSimpleList ge e m rl tys vs) :
    ∃ raw, CastArguments m (RvalList raw rl) tys vs ∧ EvalSimpleListRaw ge e m rl raw := by
  induction h with
  | esrl_nil => exact ⟨[], .cast_args_nil, .nil⟩
  | esrl_cons r rl ty tyl v vraw vl hr hcast _ ih =>
      obtain ⟨raw, hargs, hraw⟩ := ih
      exact ⟨vraw :: raw, .cast_args_cons vraw r.typeof (RvalList raw rl) ty tyl v vl
        hcast hargs, .cons r rl vraw raw hr hraw⟩

def ExprlistAppend : Exprlist → Exprlist → Exprlist
  | .Enil, rl => rl
  | .Econs r rl, tail => .Econs r (ExprlistAppend rl tail)

theorem exprlistAppend_assoc (r1 r2 r3 : Exprlist) :
    ExprlistAppend (ExprlistAppend r1 r2) r3 = ExprlistAppend r1 (ExprlistAppend r2 r3) := by
  cases r1 with
  | Enil => rfl
  | Econs r rl => simp [ExprlistAppend, exprlistAppend_assoc rl r2 r3]
termination_by r1

inductive ContextlistPrime : (Exprlist → Expr) → Prop where
  | call (rf : Expr) (pre : Exprlist) (ty : CType) (C : Expr → Expr) :
      Context .RV .RV C →
      ContextlistPrime (fun rl => C (.Ecall rf (ExprlistAppend pre rl) ty))
  | builtin (ef : ExternalFunction) (tyargs : List CType) (pre : Exprlist)
      (ty : CType) (C : Expr → Expr) :
      Context .RV .RV C →
      ContextlistPrime (fun rl => C (.Ebuiltin ef tyargs (ExprlistAppend pre rl) ty))

theorem exprlistAppend_context (r1 r2 : Exprlist) :
    Contextlist .RV (fun x => ExprlistAppend r1 (.Econs x r2)) := by
  cases r1 with
  | Enil => exact .ctx_list_head .RV (fun x => x) r2 (.ctx_top .RV)
  | Econs r rl => exact .ctx_list_tail .RV _ r (exprlistAppend_context rl r2)
termination_by r1

theorem ContextlistPrime.head {D : Exprlist → Expr} (h : ContextlistPrime D)
    (rl : Exprlist) : Context .RV .RV (fun x => D (.Econs x rl)) := by
  cases h with
  | call rf pre ty C hC =>
      exact CompCert.Cstrategy.Context.compose hC
        (.ctx_call_right .RV _ rf ty (exprlistAppend_context pre rl))
  | builtin ef tyargs pre ty C hC =>
      exact CompCert.Cstrategy.Context.compose hC
        (.ctx_builtin .RV _ ef tyargs ty (exprlistAppend_context pre rl))

theorem ContextlistPrime.tail {D : Exprlist → Expr} (h : ContextlistPrime D)
    (r : Expr) : ContextlistPrime (fun rl => D (.Econs r rl)) := by
  cases h with
  | call rf pre ty C hC =>
      rw [show (fun rl => C (.Ecall rf (ExprlistAppend pre (.Econs r rl)) ty)) =
          (fun rl => C (.Ecall rf (ExprlistAppend (ExprlistAppend pre (.Econs r .Enil)) rl) ty)) by
        funext rl; rw [exprlistAppend_assoc]; rfl]
      exact .call rf (ExprlistAppend pre (.Econs r .Enil)) ty C hC
  | builtin ef tyargs pre ty C hC =>
      rw [show (fun rl => C (.Ebuiltin ef tyargs (ExprlistAppend pre (.Econs r rl)) ty)) =
          (fun rl => C (.Ebuiltin ef tyargs
            (ExprlistAppend (ExprlistAppend pre (.Econs r .Enil)) rl) ty)) by
        funext rl; rw [exprlistAppend_assoc]; rfl]
      exact .builtin ef tyargs (ExprlistAppend pre (.Econs r .Enil)) ty C hC

theorem EvalSimpleListRaw.steps {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} {rl : Exprlist} {vs : List Val}
    (h : EvalSimpleListRaw ge e m rl vs) (D : Exprlist → Expr)
    (hD : ContextlistPrime D) :
    Smallstep.Star (CompCert.Step S ge) (.ExprState f (D rl) k e m) E0
      (.ExprState f (D (RvalList vs rl)) k e m) := by
  induction h generalizing D with
  | nil => exact Smallstep.Star.refl _
  | cons r rl v vl hr htail ih =>
      have hs1 := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) hr
        (fun x => D (.Econs x rl)) (hD.head rl)
      have hs2 := ih (fun tail => D (.Econs (.Eval v r.typeof) tail))
        (hD.tail (.Eval v r.typeof))
      simpa [RvalList, E0] using hs1.trans hs2

theorem EvalSimpleList.steps {S : ExtSpec} {ge : CGenv} {f : Function}
    {k : Cont} {e : CEnv} {m : Mem} {rl : Exprlist} {tys : List CType}
    {vs : List Val} (h : EvalSimpleList ge e m rl tys vs)
    (D : Exprlist → Expr) (hD : ContextlistPrime D) :
    ∃ raw, CastArguments m (RvalList raw rl) tys vs ∧
      Smallstep.Star (CompCert.Step S ge) (.ExprState f (D rl) k e m) E0
        (.ExprState f (D (RvalList raw rl)) k e m) := by
  obtain ⟨raw, hcast, hraw⟩ := h.toRaw
  exact ⟨raw, hcast, EvalSimpleListRaw.steps (S := S) (f := f) (k := k) hraw D hD⟩
/-! ## Strategy transition relation -/

/-- CompCert's strategy-specific expression transition relation `estep`. -/
inductive Estep (S : ExtSpec) (ge : CGenv) : CState → Trace → CState → Prop where
  | step_expr (f : Function) (r : Expr) (k : Cont) (e : CEnv) (m : Mem) (v : Val)
      (ty : CType) :
      EvalSimpleRvalue ge e m r v →
      (match r with | .Eval _ _ => False | _ => True) →
      ty = r.typeof →
      Estep S ge (.ExprState f r k e m) E0 (.ExprState f (.Eval v ty) k e m)
  | step_rvalof_volatile (f : Function) (C : Expr → Expr) (l : Expr) (ty : CType)
      (k : Cont) (e : CEnv) (m : Mem) (b : Block) (ofs : Ptrofs) (bf : Bitfield)
      (t : Trace) (v : Val) :
      Leftcontext .RV .RV C → EvalSimpleLvalue ge e m l b ofs bf →
      DerefLoc ge ty m b ofs bf t v → ty = l.typeof → typeIsVolatile ty = true →
      Estep S ge (.ExprState f (C (.Evalof l ty)) k e m)
        t (.ExprState f (C (.Eval v ty)) k e m)
  | step_seqand_true (f : Function) (C : Expr → Expr) (r1 r2 : Expr) (ty : CType)
      (k : Cont) (e : CEnv) (m : Mem) (v : Val) :
      Leftcontext .RV .RV C → EvalSimpleRvalue ge e m r1 v →
      boolVal v r1.typeof m = some true →
      Estep S ge (.ExprState f (C (.Eseqand r1 r2 ty)) k e m)
        E0 (.ExprState f (C (.Eparen r2 typeBool ty)) k e m)
  | step_seqand_false (f : Function) (C : Expr → Expr) (r1 r2 : Expr) (ty : CType)
      (k : Cont) (e : CEnv) (m : Mem) (v : Val) :
      Leftcontext .RV .RV C → EvalSimpleRvalue ge e m r1 v →
      boolVal v r1.typeof m = some false →
      Estep S ge (.ExprState f (C (.Eseqand r1 r2 ty)) k e m)
        E0 (.ExprState f (C (.Eval (.Vint 0) ty)) k e m)
  | step_seqor_true (f : Function) (C : Expr → Expr) (r1 r2 : Expr) (ty : CType)
      (k : Cont) (e : CEnv) (m : Mem) (v : Val) :
      Leftcontext .RV .RV C → EvalSimpleRvalue ge e m r1 v →
      boolVal v r1.typeof m = some true →
      Estep S ge (.ExprState f (C (.Eseqor r1 r2 ty)) k e m)
        E0 (.ExprState f (C (.Eval (.Vint 1) ty)) k e m)
  | step_seqor_false (f : Function) (C : Expr → Expr) (r1 r2 : Expr) (ty : CType)
      (k : Cont) (e : CEnv) (m : Mem) (v : Val) :
      Leftcontext .RV .RV C → EvalSimpleRvalue ge e m r1 v →
      boolVal v r1.typeof m = some false →
      Estep S ge (.ExprState f (C (.Eseqor r1 r2 ty)) k e m)
        E0 (.ExprState f (C (.Eparen r2 typeBool ty)) k e m)
  | step_condition (f : Function) (C : Expr → Expr) (r1 r2 r3 : Expr) (ty : CType)
      (k : Cont) (e : CEnv) (m : Mem) (v : Val) (b : Bool) :
      Leftcontext .RV .RV C → EvalSimpleRvalue ge e m r1 v →
      boolVal v r1.typeof m = some b →
      Estep S ge (.ExprState f (C (.Econdition r1 r2 r3 ty)) k e m)
        E0 (.ExprState f (C (.Eparen (if b then r2 else r3) ty ty)) k e m)
  | step_assign (f : Function) (C : Expr → Expr) (l r : Expr) (ty : CType)
      (k : Cont) (e : CEnv) (m : Mem) (b : Block) (ofs : Ptrofs) (bf : Bitfield)
      (v v1 : Val) (t : Trace) (m' : Mem) (v' : Val) :
      Leftcontext .RV .RV C → EvalSimpleLvalue ge e m l b ofs bf →
      EvalSimpleRvalue ge e m r v → semCast v r.typeof l.typeof m = some v1 →
      AssignLoc ge l.typeof m b ofs bf v1 t m' v' → ty = l.typeof →
      Estep S ge (.ExprState f (C (.Eassign l r ty)) k e m)
        t (.ExprState f (C (.Eval v' ty)) k e m')
  | step_assignop (f : Function) (C : Expr → Expr) (op : BinaryOperation)
      (l r : Expr) (tyres ty : CType) (k : Cont) (e : CEnv) (m : Mem)
      (b : Block) (ofs : Ptrofs) (bf : Bitfield) (v1 v2 v3 v4 : Val)
      (t1 t2 : Trace) (m' : Mem) (v' : Val) (t : Trace) :
      Leftcontext .RV .RV C → EvalSimpleLvalue ge e m l b ofs bf →
      DerefLoc ge l.typeof m b ofs bf t1 v1 → EvalSimpleRvalue ge e m r v2 →
      semBinaryOperation ge.genvCenv op v1 l.typeof v2 r.typeof m = some v3 →
      semCast v3 tyres l.typeof m = some v4 →
      AssignLoc ge l.typeof m b ofs bf v4 t2 m' v' → ty = l.typeof →
      t = t1 ++ t2 →
      Estep S ge (.ExprState f (C (.Eassignop op l r tyres ty)) k e m)
        t (.ExprState f (C (.Eval v' ty)) k e m')
  | step_assignop_stuck (f : Function) (C : Expr → Expr) (op : BinaryOperation)
      (l r : Expr) (tyres ty : CType) (k : Cont) (e : CEnv) (m : Mem)
      (b : Block) (ofs : Ptrofs) (bf : Bitfield) (v1 v2 : Val) (t : Trace) :
      Leftcontext .RV .RV C → EvalSimpleLvalue ge e m l b ofs bf →
      DerefLoc ge l.typeof m b ofs bf t v1 → EvalSimpleRvalue ge e m r v2 →
      (match semBinaryOperation ge.genvCenv op v1 l.typeof v2 r.typeof m with
       | none => True
       | some v3 => match semCast v3 tyres l.typeof m with
         | none => True
         | some v4 => ∀ t2 m' v', ¬ AssignLoc ge l.typeof m b ofs bf v4 t2 m' v') →
      ty = l.typeof →
      Estep S ge (.ExprState f (C (.Eassignop op l r tyres ty)) k e m) t .Stuckstate
  | step_postincr (f : Function) (C : Expr → Expr) (id : IncrOrDecr)
      (l : Expr) (ty : CType) (k : Cont) (e : CEnv) (m : Mem)
      (b : Block) (ofs : Ptrofs) (bf : Bitfield) (v1 v2 v3 : Val)
      (t1 t2 : Trace) (m' : Mem) (v' : Val) (t : Trace) :
      Leftcontext .RV .RV C → EvalSimpleLvalue ge e m l b ofs bf →
      DerefLoc ge ty m b ofs bf t1 v1 →
      semIncrdecr ge.genvCenv id v1 ty m = some v2 →
      semCast v2 (incrdecrType ty) ty m = some v3 →
      AssignLoc ge ty m b ofs bf v3 t2 m' v' → ty = l.typeof → t = t1 ++ t2 →
      Estep S ge (.ExprState f (C (.Epostincr id l ty)) k e m)
        t (.ExprState f (C (.Eval v1 ty)) k e m')
  | step_postincr_stuck (f : Function) (C : Expr → Expr) (id : IncrOrDecr)
      (l : Expr) (ty : CType) (k : Cont) (e : CEnv) (m : Mem)
      (b : Block) (ofs : Ptrofs) (bf : Bitfield) (v1 : Val) (t : Trace) :
      Leftcontext .RV .RV C → EvalSimpleLvalue ge e m l b ofs bf →
      DerefLoc ge ty m b ofs bf t v1 →
      (match semIncrdecr ge.genvCenv id v1 ty m with
       | none => True
       | some v2 => match semCast v2 (incrdecrType ty) ty m with
         | none => True
         | some v3 => ∀ t2 m' v', ¬ AssignLoc ge l.typeof m b ofs bf v3 t2 m' v') →
      ty = l.typeof →
      Estep S ge (.ExprState f (C (.Epostincr id l ty)) k e m) t .Stuckstate
  | step_comma (f : Function) (C : Expr → Expr) (r1 r2 : Expr) (ty : CType)
      (k : Cont) (e : CEnv) (m : Mem) (v : Val) :
      Leftcontext .RV .RV C → EvalSimpleRvalue ge e m r1 v → ty = r2.typeof →
      Estep S ge (.ExprState f (C (.Ecomma r1 r2 ty)) k e m)
        E0 (.ExprState f (C r2) k e m)
  | step_paren (f : Function) (C : Expr → Expr) (r : Expr) (tycast ty : CType)
      (k : Cont) (e : CEnv) (m : Mem) (v1 v : Val) :
      Leftcontext .RV .RV C → EvalSimpleRvalue ge e m r v1 →
      semCast v1 r.typeof tycast m = some v →
      Estep S ge (.ExprState f (C (.Eparen r tycast ty)) k e m)
        E0 (.ExprState f (C (.Eval v ty)) k e m)
  | step_call (f : Function) (C : Expr → Expr) (rf : Expr) (rargs : Exprlist)
      (ty : CType) (k : Cont) (e : CEnv) (m : Mem) (targs : List CType)
      (tres : CType) (cconv : CallingConvention) (vf : Val) (vargs : List Val)
      (fd : CFundefC) :
      Leftcontext .RV .RV C → classifyFun rf.typeof = .f targs tres cconv →
      EvalSimpleRvalue ge e m rf vf → EvalSimpleList ge e m rargs targs vargs →
      Genv.findFunct ge.genvGenv vf = some fd →
      typeOfFundef fd = .Tfunction targs tres cconv →
      Estep S ge (.ExprState f (C (.Ecall rf rargs ty)) k e m)
        E0 (.Callstate fd vargs (.Kcall f e C ty k) m)
  | step_builtin (f : Function) (C : Expr → Expr) (ef : ExternalFunction)
      (tyargs : List CType) (rargs : Exprlist) (ty : CType) (k : Cont) (e : CEnv)
      (m : Mem) (vargs : List Val) (t : Trace) (vres : Val) (m' : Mem) :
      Leftcontext .RV .RV C → EvalSimpleList ge e m rargs tyargs vargs →
      externalCall S ef ge vargs m t vres m' →
      Estep S ge (.ExprState f (C (.Ebuiltin ef tyargs rargs ty)) k e m)
        t (.ExprState f (C (.Eval vres ty)) k e m')

/-- The strategy uses its own expression steps and shares all statement,
    function-call and return steps with `Csem`. -/
def Step (S : ExtSpec) (ge : CGenv) (st : CState) (t : Trace) (st' : CState) : Prop :=
  Estep S ge st t st' ∨ Sstep S ge st t st'

private theorem starToPlusOfNe {State : Type} {step : State → Trace → State → Prop}
    {s1 s2 : State} {t : Trace} (h : Smallstep.Star step s1 t s2) (hne : s1 ≠ s2) :
    Smallstep.Plus step s1 t s2 := by
  cases h with
  | refl => exact False.elim (hne rfl)
  | step hs htail => exact .left hs htail

/-- Every non-stuck strategy expression step is simulated by one or more Csem
steps.  The two stuck cases are isolated in `estepSimulationStuck` below. -/
theorem estepSimulationNonstuck {S : ExtSpec} {ge : CGenv} {s1 s2 : CState} {t : Trace}
    (h : Estep S ge s1 t s2) (hnon : s2 ≠ .Stuckstate) :
    Smallstep.Plus (CompCert.Step S ge) s1 t s2 := by
  cases h with
  | step_expr f r k e m v ty heval hnot hty =>
      subst ty
      have hs := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => x) (.ctx_top .RV)
      apply starToPlusOfNe hs
      intro heq
      cases r <;> simp_all
  | step_rvalof_volatile f C l ty k e m b ofs bf t v hleft hl hderef hty _ =>
      subst ty
      have hC := hleft.toContext
      have hs := EvalSimpleLvalue.steps (S := S) (f := f) (k := k) hl
        (fun x => C (.Evalof x l.typeof))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_rvalof .LV (fun x => x) l.typeof (.ctx_top .LV)))
      have hlast : CompCert.Step S ge
          (.ExprState f (C (.Evalof (.Eloc b ofs bf l.typeof) l.typeof)) k e m) t
          (.ExprState f (C (.Eval v l.typeof)) k e m) :=
        .inl (.step_rred C f _ k e m t _ m (.red_rvalof b ofs bf l.typeof m t v hderef) hC)
      simpa [E0] using Smallstep.Plus.starTrans hs (Smallstep.Plus.one hlast)
  | step_seqand_true f C r1 r2 ty k e m v hleft heval hbool =>
      have hC := hleft.toContext
      have hs := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Eseqand x r2 ty))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_seqand .RV (fun x => x) r2 ty (.ctx_top .RV)))
      have hlast : CompCert.Step S ge
          (.ExprState f (C (.Eseqand (.Eval v r1.typeof) r2 ty)) k e m) E0
          (.ExprState f (C (.Eparen r2 typeBool ty)) k e m) :=
        .inl (.step_rred C f _ k e m E0 _ m (.red_seqand_true v r1.typeof r2 ty m hbool) hC)
      simpa [E0] using Smallstep.Plus.starTrans hs (Smallstep.Plus.one hlast)
  | step_seqand_false f C r1 r2 ty k e m v hleft heval hbool =>
      have hC := hleft.toContext
      have hs := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Eseqand x r2 ty))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_seqand .RV (fun x => x) r2 ty (.ctx_top .RV)))
      have hlast : CompCert.Step S ge
          (.ExprState f (C (.Eseqand (.Eval v r1.typeof) r2 ty)) k e m) E0
          (.ExprState f (C (.Eval (.Vint 0) ty)) k e m) :=
        .inl (.step_rred C f _ k e m E0 _ m (.red_seqand_false v r1.typeof r2 ty m hbool) hC)
      simpa [E0] using Smallstep.Plus.starTrans hs (Smallstep.Plus.one hlast)
  | step_seqor_true f C r1 r2 ty k e m v hleft heval hbool =>
      have hC := hleft.toContext
      have hs := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Eseqor x r2 ty))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_seqor .RV (fun x => x) r2 ty (.ctx_top .RV)))
      have hlast : CompCert.Step S ge
          (.ExprState f (C (.Eseqor (.Eval v r1.typeof) r2 ty)) k e m) E0
          (.ExprState f (C (.Eval (.Vint 1) ty)) k e m) :=
        .inl (.step_rred C f _ k e m E0 _ m (.red_seqor_true v r1.typeof r2 ty m hbool) hC)
      simpa [E0] using Smallstep.Plus.starTrans hs (Smallstep.Plus.one hlast)
  | step_seqor_false f C r1 r2 ty k e m v hleft heval hbool =>
      have hC := hleft.toContext
      have hs := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Eseqor x r2 ty))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_seqor .RV (fun x => x) r2 ty (.ctx_top .RV)))
      have hlast : CompCert.Step S ge
          (.ExprState f (C (.Eseqor (.Eval v r1.typeof) r2 ty)) k e m) E0
          (.ExprState f (C (.Eparen r2 typeBool ty)) k e m) :=
        .inl (.step_rred C f _ k e m E0 _ m (.red_seqor_false v r1.typeof r2 ty m hbool) hC)
      simpa [E0] using Smallstep.Plus.starTrans hs (Smallstep.Plus.one hlast)
  | step_condition f C r1 r2 r3 ty k e m v b hleft heval hbool =>
      have hC := hleft.toContext
      have hs := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Econdition x r2 r3 ty))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_condition .RV (fun x => x) r2 r3 ty (.ctx_top .RV)))
      have hlast : CompCert.Step S ge
          (.ExprState f (C (.Econdition (.Eval v r1.typeof) r2 r3 ty)) k e m) E0
          (.ExprState f (C (.Eparen (if b then r2 else r3) ty ty)) k e m) :=
        .inl (.step_rred C f _ k e m E0 _ m (.red_condition v r1.typeof r2 r3 ty b m hbool) hC)
      simpa [E0] using Smallstep.Plus.starTrans hs (Smallstep.Plus.one hlast)
  | step_assign f C l r ty k e m b ofs bf v v1 t m' v' hleft hl hr hcast hstore hty =>
      subst ty
      have hC := hleft.toContext
      have hs1 := EvalSimpleLvalue.steps (S := S) (f := f) (k := k) hl
        (fun x => C (.Eassign x r l.typeof))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_assign_left .LV (fun x => x) r l.typeof (.ctx_top .LV)))
      have hs2 := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) hr
        (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
            (.ctx_top .RV)))
      have hlast : CompCert.Step S ge
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof) (.Eval v r.typeof) l.typeof)) k e m) t
          (.ExprState f (C (.Eval v' l.typeof)) k e m') :=
        .inl (.step_rred C f _ k e m t _ m'
          (.red_assign b ofs l.typeof bf v r.typeof m v1 t m' v' hcast hstore) hC)
      simpa [E0, List.append_assoc] using
        Smallstep.Plus.starTrans (hs1.trans hs2) (Smallstep.Plus.one hlast)
  | step_comma f C r1 r2 ty k e m v hleft heval hty =>
      subst ty
      have hC := hleft.toContext
      have hs := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Ecomma x r2 r2.typeof))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_comma .RV (fun x => x) r2 r2.typeof (.ctx_top .RV)))
      have hlast : CompCert.Step S ge
          (.ExprState f (C (.Ecomma (.Eval v r1.typeof) r2 r2.typeof)) k e m) E0
          (.ExprState f (C r2) k e m) :=
        .inl (.step_rred C f _ k e m E0 _ m (.red_comma v r1.typeof r2 r2.typeof m rfl) hC)
      simpa [E0] using Smallstep.Plus.starTrans hs (Smallstep.Plus.one hlast)
  | step_paren f C r tycast ty k e m v1 v hleft heval hcast =>
      have hC := hleft.toContext
      have hs := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) heval
        (fun x => C (.Eparen x tycast ty))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_paren .RV (fun x => x) tycast ty (.ctx_top .RV)))
      have hlast : CompCert.Step S ge
          (.ExprState f (C (.Eparen (.Eval v1 r.typeof) tycast ty)) k e m) E0
          (.ExprState f (C (.Eval v ty)) k e m) :=
        .inl (.step_rred C f _ k e m E0 _ m
          (.red_paren v1 r.typeof tycast ty m v hcast) hC)
      simpa [E0] using Smallstep.Plus.starTrans hs (Smallstep.Plus.one hlast)
  | step_assignop f C op l r tyres ty k e m b ofs bf v1 v2 v3 v4 t1 t2 m' v' t
      hleft hl hderef hr hbin hcast hstore hty ht =>
      subst ty
      subst t
      have hC := hleft.toContext
      have hs1 := EvalSimpleLvalue.steps (S := S) (f := f) (k := k) hl
        (fun x => C (.Eassignop op x r tyres l.typeof))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_assignop_left .LV (fun x => x) op r tyres l.typeof (.ctx_top .LV)))
      have hs2 := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) hr
        (fun x => C (.Eassignop op (.Eloc b ofs bf l.typeof) x tyres l.typeof))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_assignop_right .RV (fun x => x) op (.Eloc b ofs bf l.typeof)
            tyres l.typeof (.ctx_top .RV)))
      have h1 : CompCert.Step S ge
          (.ExprState f (C (.Eassignop op (.Eloc b ofs bf l.typeof)
            (.Eval v2 r.typeof) tyres l.typeof)) k e m) t1
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m) :=
        .inl (.step_rred C f _ k e m t1 _ m
          (.red_assignop op b ofs l.typeof bf v2 r.typeof tyres m t1 v1 hderef) hC)
      have hbinC : Context .RV .RV
          (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
            (.ctx_top .RV))
      have h2 : CompCert.Step S ge
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m) E0
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Eval v3 tyres) l.typeof)) k e m) :=
        .inl (.step_rred
          (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)) f _ k e m E0 _ m
          (.red_binop op v1 l.typeof v2 r.typeof tyres m v3 hbin) hbinC)
      have h3 : CompCert.Step S ge
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Eval v3 tyres) l.typeof)) k e m) t2
          (.ExprState f (C (.Eval v' l.typeof)) k e m') :=
        .inl (.step_rred C f _ k e m t2 _ m'
          (.red_assign b ofs l.typeof bf v3 tyres m v4 t2 m' v' hcast hstore) hC)
      have hp := Smallstep.Plus.starTrans (hs1.trans hs2)
        (Smallstep.Plus.three h1 h2 h3)
      simpa [E0, List.append_assoc] using hp
  | step_postincr f C id l ty k e m b ofs bf v1 v2 v3 t1 t2 m' v' t
      hleft hl hderef hincr hcast hstore hty ht =>
      subst ty
      subst t
      have hC := hleft.toContext
      have hs := EvalSimpleLvalue.steps (S := S) (f := f) (k := k) hl
        (fun x => C (.Epostincr id x l.typeof))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_postincr .LV (fun x => x) id l.typeof (.ctx_top .LV)))
      let op : BinaryOperation := match id with | .Incr => .Oadd | .Decr => .Osub
      have h1 : CompCert.Step S ge
          (.ExprState f (C (.Epostincr id (.Eloc b ofs bf l.typeof) l.typeof)) k e m) t1
          (.ExprState f (C (.Ecomma
            (.Eassign (.Eloc b ofs bf l.typeof)
              (.Ebinop op (.Eval v1 l.typeof) (.Eval (.Vint 1) typeInt32s)
                (incrdecrType l.typeof)) l.typeof)
            (.Eval v1 l.typeof) l.typeof)) k e m) := by
        refine .inl (.step_rred C f _ k e m t1 _ m
          (.red_postincr id b ofs l.typeof bf m t1 v1 op hderef ?_) hC)
        cases id <;> rfl
      have hbin : semBinaryOperation ge.genvCenv op v1 l.typeof (.Vint 1) typeInt32s m =
          some v2 := by cases id <;> exact hincr
      have hbinC : Context .RV .RV (fun x => C (.Ecomma
          (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)
          (.Eval v1 l.typeof) l.typeof)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_comma .RV _ (.Eval v1 l.typeof) l.typeof
            (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
              (.ctx_top .RV)))
      have h2 : CompCert.Step S ge _ E0 _ :=
        .inl (.step_rred _ f _ k e m E0 _ m
          (.red_binop op v1 l.typeof (.Vint 1) typeInt32s (incrdecrType l.typeof) m v2 hbin)
          hbinC)
      have hassignC : Context .RV .RV
          (fun x => C (.Ecomma x (.Eval v1 l.typeof) l.typeof)) :=
        CompCert.Cstrategy.Context.compose hC
          (.ctx_comma .RV (fun x => x) (.Eval v1 l.typeof) l.typeof (.ctx_top .RV))
      have h3 : CompCert.Step S ge _ t2 _ :=
        .inl (.step_rred _ f _ k e m t2 _ m'
          (.red_assign b ofs l.typeof bf v2 (incrdecrType l.typeof) m v3 t2 m' v'
            hcast hstore) hassignC)
      have h4 : CompCert.Step S ge
          (.ExprState f (C (.Ecomma (.Eval v' l.typeof) (.Eval v1 l.typeof) l.typeof)) k e m') E0
          (.ExprState f (C (.Eval v1 l.typeof)) k e m') :=
        .inl (.step_rred C f _ k e m' E0 _ m'
          (.red_comma v' l.typeof (.Eval v1 l.typeof) l.typeof m' rfl) hC)
      have hp := Smallstep.Plus.starTrans hs (Smallstep.Plus.four h1 h2 h3 h4)
      simpa [E0, List.append_assoc] using hp
  | step_assignop_stuck => exact False.elim (hnon rfl)
  | step_postincr_stuck => exact False.elim (hnon rfl)

  | step_call f C rf rargs ty k e m targs tres cc vf vargs fd hleft hclass hrf hargs
      hfind htype =>
      have hC := hleft.toContext
      have hs1 := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) hrf
        (fun x => C (.Ecall x rargs ty))
        (CompCert.Cstrategy.Context.compose hC
          (.ctx_call_left .RV (fun x => x) rargs ty (.ctx_top .RV)))
      obtain ⟨raw, hcast, hs2⟩ := EvalSimpleList.steps (S := S) (f := f) (k := k)
        hargs (fun args => C (.Ecall (.Eval vf rf.typeof) args ty))
        (.call (.Eval vf rf.typeof) .Enil ty C hC)
      have hcall : Callred ge (.Ecall (.Eval vf rf.typeof) (RvalList raw rargs) ty) m
          fd vargs ty :=
        .red_call vf rf.typeof m targs tres cc (RvalList raw rargs) ty fd vargs
          hfind hcast htype hclass
      have hlast : CompCert.Step S ge
          (.ExprState f (C (.Ecall (.Eval vf rf.typeof) (RvalList raw rargs) ty)) k e m) E0
          (.Callstate fd vargs (.Kcall f e C ty k) m) :=
        .inl (.step_call C f _ k e m fd vargs ty hcall hC)
      simpa [E0, List.append_assoc] using
        Smallstep.Plus.starTrans (hs1.trans hs2) (Smallstep.Plus.one hlast)
  | step_builtin f C ef tyargs rargs ty k e m vargs t vres m' hleft hargs hcall =>
      have hC := hleft.toContext
      obtain ⟨raw, hcast, hs⟩ := EvalSimpleList.steps (S := S) (f := f) (k := k)
        hargs (fun args => C (.Ebuiltin ef tyargs args ty))
        (.builtin ef tyargs .Enil ty C hC)
      have hlast : CompCert.Step S ge
          (.ExprState f (C (.Ebuiltin ef tyargs (RvalList raw rargs) ty)) k e m) t
          (.ExprState f (C (.Eval vres ty)) k e m') :=
        .inl (.step_rred C f _ k e m t _ m'
          (.red_builtin ef tyargs (RvalList raw rargs) ty m vargs t vres m' hcast hcall) hC)
      simpa [E0] using Smallstep.Plus.starTrans hs (Smallstep.Plus.one hlast)

theorem stepSimulationNonstuck {S : ExtSpec} {ge : CGenv} {s1 s2 : CState} {t : Trace}
    (h : Step S ge s1 t s2) (hnon : s2 ≠ .Stuckstate) :
    Smallstep.Plus (CompCert.Step S ge) s1 t s2 := by
  rcases h with h | h
  · exact estepSimulationNonstuck h hnon
  · exact Smallstep.Plus.one (.inr h)

/-- The deterministic strategy as a whole-program transition semantics. -/
def semantics (S : ExtSpec) (p : CsyntaxProgram) : Smallstep.Semantics where
  State := CState
  step := Step S (globalenvC p)
  initialState := InitialState p
  finalState := FinalState

/-- The nondeterministic C semantics packaged for the generic small-step
library.  Kept here until `CsemRel` itself exposes this wrapper. -/
def csemSemantics (S : ExtSpec) (p : CsyntaxProgram) : Smallstep.Semantics where
  State := CState
  step := CompCert.Step S (globalenvC p)
  initialState := InitialState p
  finalState := FinalState

/-- Safety for a C state at a fixed global environment. -/
def Safe (S : ExtSpec) (ge : CGenv) (s : CState) : Prop :=
  ∀ s', Smallstep.Star (CompCert.Step S ge) s E0 s' →
    (∃ r, FinalState s' r) ∨ (∃ t s'', CompCert.Step S ge s' t s'')

theorem safe_steps {S : ExtSpec} {ge : CGenv} {s s' : CState}
    (hs : Safe S ge s) (hsteps : Smallstep.Star (CompCert.Step S ge) s E0 s') :
    Safe S ge s' := by
  intro s'' htail
  exact hs s'' (by simpa [E0] using hsteps.trans htail)

theorem star_safe {S : ExtSpec} {ge : CGenv} {s1 s2 s3 : CState} {t : Trace}
    (hs : Safe S ge s1)
    (h12 : Smallstep.Star (CompCert.Step S ge) s1 E0 s2)
    (h23 : Safe S ge s2 → Smallstep.Star (CompCert.Step S ge) s2 t s3) :
    Smallstep.Star (CompCert.Step S ge) s1 t s3 := by
  simpa [E0] using h12.trans (h23 (safe_steps hs h12))

theorem plus_safe {S : ExtSpec} {ge : CGenv} {s1 s2 s3 : CState} {t : Trace}
    (hs : Safe S ge s1)
    (h12 : Smallstep.Star (CompCert.Step S ge) s1 E0 s2)
    (h23 : Safe S ge s2 → Smallstep.Plus (CompCert.Step S ge) s2 t s3) :
    Smallstep.Plus (CompCert.Step S ge) s1 t s3 := by
  simpa [E0] using Smallstep.Plus.starTrans h12 (h23 (safe_steps hs h12))

/-! ## Local kind invariants -/

/-- Whether an expression syntactically denotes an l-value or an r-value. -/
def ExprKind : Expr → Kind
  | .Eloc _ _ _ _ | .Evar _ _ | .Ederef _ _ | .Efield _ _ _ => .LV
  | _ => .RV

theorem lred_kind {ge : CGenv} {e : CEnv} {a : Expr} {m : Mem} {a' : Expr} {m' : Mem} :
    Lred ge e a m a' m' → ExprKind a = .LV := by
  intro h; cases h <;> rfl

theorem rred_kind {S : ExtSpec} {ge : CGenv} {a : Expr} {m : Mem} {t : Trace}
    {a' : Expr} {m' : Mem} : Rred S ge a m t a' m' → ExprKind a = .RV := by
  intro h; cases h <;> rfl

theorem callred_kind {ge : CGenv} {a : Expr} {m : Mem} {fd : CFundefC}
    {args : List Val} {ty : CType} : Callred ge a m fd args ty → ExprKind a = .RV := by
  intro h; cases h <;> rfl

theorem context_kind (a : Expr) : ∀ {frm to : Kind} {C : Expr → Expr},
    Context frm to C → ExprKind a = frm → ExprKind (C a) = to
  | _, _, _, .ctx_top _, h => h
  | _, _, _, .ctx_deref _ _ _ _, _ => rfl
  | _, _, _, .ctx_field _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_rvalof _ _ _ _, _ => rfl
  | _, _, _, .ctx_addrof _ _ _ _, _ => rfl
  | _, _, _, .ctx_unop _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_binop_left _ _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_binop_right _ _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_cast _ _ _ _, _ => rfl
  | _, _, _, .ctx_seqand _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_seqor _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_condition _ _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_assign_left _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_assign_right _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_assignop_left _ _ _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_assignop_right _ _ _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_postincr _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_call_left _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_call_right _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_builtin _ _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_comma _ _ _ _ _, _ => rfl
  | _, _, _, .ctx_paren _ _ _ _ _, _ => rfl

theorem imm_safe_kind (S : ExtSpec) (ge : CGenv) (e : CEnv) (k : Kind)
    (a : Expr) (m : Mem) : ImmSafe S ge e k a m → ExprKind a = k := by
  intro h
  cases h
  case imm_safe_val => rfl
  case imm_safe_loc => rfl
  case imm_safe_lred =>
    rename_i C a0 a' m' hctx hred
    exact context_kind a0 hctx (lred_kind hred)
  case imm_safe_rred =>
    rename_i C a0 t a' m' hctx hred
    exact context_kind a0 hctx (rred_kind hred)
  case imm_safe_callred =>
    rename_i C a0 fd args ty hctx hred
    exact context_kind a0 hctx (callred_kind hred)

theorem safe_imm_safe {S : ExtSpec} {ge : CGenv} {f : Function}
    {C : Expr → Expr} {a : Expr} {k : Cont} {e : CEnv} {m : Mem} {K : Kind}
    (hsafe : Safe S ge (.ExprState f (C a) k e m))
    (hctx : Context K .RV C) : ImmSafe S ge e K a m := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hstep : CompCert.Step S ge (.ExprState f (C a) k e m) E0 .Stuckstate :=
    .inl (.step_stuck C f a k e m K hctx hnot)
  rcases hsafe .Stuckstate (Smallstep.Star.one hstep) with hfinal | hnext
  · rcases hfinal with ⟨r, hfinal⟩
    cases hfinal
  · rcases hnext with ⟨t, s', hnext⟩
    rcases hnext with hnext | hnext <;> cases hnext

theorem safe_expr_kind {S : ExtSpec} {ge : CGenv} {frm : Kind}
    {C : Expr → Expr} {f : Function} {a : Expr} {k : Cont} {e : CEnv} {m : Mem}
    (hctx : Context frm .RV C)
    (hsafe : Safe S ge (.ExprState f (C a) k e m)) : ExprKind a = frm :=
  imm_safe_kind S ge e frm a m (safe_imm_safe hsafe hctx)

end Cstrategy
end CompCert
