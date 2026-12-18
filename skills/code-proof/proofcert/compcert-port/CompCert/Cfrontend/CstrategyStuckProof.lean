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
from 2026-09-26 to 2026-11-11 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import CompCert.Cfrontend.Cstrategy

/-!
# Simulation of the stuck Cstrategy steps

`Cstrategy.estepSimulationNonstuck` handles every transition whose target is
not `Stuckstate`.  This module supplies the immediate-safety inversions needed
by the two remaining constructors and closes the full expression-step
simulation theorem.
-/

namespace CompCert
namespace CstrategyStuckProof

open Cstrategy

def ExprlistAllValues : Exprlist → Prop
  | .Enil => True
  | .Econs (.Eval _ _) rl => ExprlistAllValues rl
  | .Econs _ _ => False

/-- The inversion information exposed by an immediately safe expression.
    This is `Cstrategy.v`'s `invert_expr_prop`. -/
def InvertExprProp (S : ExtSpec) (ge : CGenv) (e : CEnv) (a : Expr) (m : Mem) : Prop :=
  match a with
  | .Eloc _ _ _ _ => False
  | .Evar x _ =>
      ∃ b, e.get x = some (b, a.typeof) ∨
        (e.get x = none ∧ Genv.findSymbol ge.genvGenv x = some b)
  | .Ederef (.Eval v _) _ => ∃ b ofs, v = .Vptr b ofs
  | .Eaddrof (.Eloc _ _ bf _) _ => bf = .Full
  | .Efield (.Eval v ty1) f _ =>
      ∃ b ofs, v = .Vptr b ofs ∧
        (match ty1 with
         | .Tstruct id _ => ∃ co delta bf, ge.genvCenv.get id = some co ∧
             fieldOffset ge.genvCenv f co.coMembers = .OK (delta, bf)
         | .Tunion id _ => ∃ co delta bf, ge.genvCenv.get id = some co ∧
             unionFieldOffset ge.genvCenv f co.coMembers = .OK (delta, bf)
         | _ => False)
  | .Eval _ _ => False
  | .Evalof (.Eloc b ofs bf ty') ty =>
      ty' = ty ∧ ∃ t v, DerefLoc ge ty m b ofs bf t v
  | .Eunop op (.Eval v1 ty1) _ => ∃ v, semUnaryOperation op v1 ty1 m = some v
  | .Ebinop op (.Eval v1 ty1) (.Eval v2 ty2) _ =>
      ∃ v, semBinaryOperation ge.genvCenv op v1 ty1 v2 ty2 m = some v
  | .Ecast (.Eval v1 ty1) ty => ∃ v, semCast v1 ty1 ty m = some v
  | .Eseqand (.Eval v1 ty1) _ _ => ∃ b, boolVal v1 ty1 m = some b
  | .Eseqor (.Eval v1 ty1) _ _ => ∃ b, boolVal v1 ty1 m = some b
  | .Econdition (.Eval v1 ty1) _ _ _ => ∃ b, boolVal v1 ty1 m = some b
  | .Eassign (.Eloc b ofs bf ty1) (.Eval v2 ty2) ty =>
      ∃ v m' v' t, ty = ty1 ∧ semCast v2 ty2 ty1 m = some v ∧
        AssignLoc ge ty1 m b ofs bf v t m' v'
  | .Eassignop _ (.Eloc b ofs bf ty1) (.Eval _ _) _ ty =>
      ∃ t v1, ty = ty1 ∧ DerefLoc ge ty1 m b ofs bf t v1
  | .Epostincr _ (.Eloc b ofs bf ty1) ty =>
      ∃ t v1, ty = ty1 ∧ DerefLoc ge ty m b ofs bf t v1
  | .Ecomma (.Eval _ _) r2 ty => r2.typeof = ty
  | .Eparen (.Eval v1 ty1) tycast _ => ∃ v, semCast v1 ty1 tycast m = some v
  | .Ecall (.Eval vf tyf) rargs _ =>
      ExprlistAllValues rargs →
      ∃ tyargs tyres cconv fd vl,
        classifyFun tyf = .f tyargs tyres cconv ∧
        Genv.findFunct ge.genvGenv vf = some fd ∧
        CastArguments m rargs tyargs vl ∧
        typeOfFundef fd = .Tfunction tyargs tyres cconv
  | .Ebuiltin ef tyargs rargs _ =>
      ExprlistAllValues rargs →
      ∃ vargs t vres m', CastArguments m rargs tyargs vargs ∧
        externalCall S ef ge vargs m t vres m'
  | _ => True

theorem lred_invert {S : ExtSpec} {ge : CGenv} {e : CEnv}
    {l : Expr} {m : Mem} {l' : Expr} {m' : Mem}
    (h : Lred ge e l m l' m') : InvertExprProp S ge e l m := by
  cases h
  case red_var_local => exact ⟨_, Or.inl (by assumption)⟩
  case red_var_global => exact ⟨_, Or.inr ⟨by assumption, by assumption⟩⟩
  case red_deref => exact ⟨_, _, rfl⟩
  case red_field_struct => exact ⟨_, _, rfl, _, _, _, by assumption, by assumption⟩
  case red_field_union => exact ⟨_, _, rfl, _, _, _, by assumption, by assumption⟩

theorem rred_invert {S : ExtSpec} {ge : CGenv} {e : CEnv}
    {r : Expr} {m : Mem} {t : Trace} {r' : Expr} {m' : Mem}
    (h : Rred S ge r m t r' m') : InvertExprProp S ge e r m := by
  cases h <;>
    first
      | trivial
      | assumption
      | exact ⟨_, by assumption⟩
      | exact ⟨rfl, _, _, by assumption⟩
      | exact ⟨_, _, rfl, by assumption⟩
      | exact ⟨_, _, _, _, rfl, by assumption, by assumption⟩
      | exact fun _ => ⟨_, _, _, _, by assumption, by assumption⟩

theorem callred_invert {S : ExtSpec} {ge : CGenv} {e : CEnv}
    {r : Expr} {fd : CFundefC} {args : List Val} {ty : CType} {m : Mem}
    (h : Callred ge r m fd args ty) : InvertExprProp S ge e r m := by
  cases h
  rename_i vf tyf tyargs tyres cconv el hclass hfind htype hcast
  exact fun _ => ⟨tyargs, tyres, cconv, fd, args, hclass, hfind, hcast, htype⟩

macro "invctx" C:ident ih:ident : tactic => `(tactic| (
  intro a m hinv
  have h := $ih:ident a m hinv
  simp only []
  cases hx : $C:ident a <;> rw [hx] at h <;> first | trivial | exact h.elim))

macro "invctxr" C:ident e1:ident ih:ident : tactic => `(tactic| (
  intro a m hinv
  have h := $ih:ident a m hinv
  simp only []
  cases $e1:ident <;> cases hx : $C:ident a <;> rw [hx] at h <;>
    first | trivial | exact h.elim))

set_option maxHeartbeats 4000000 in
theorem invertExprContext {S : ExtSpec} {ge : CGenv} {e : CEnv} :
    ∀ {frm to : Kind} {C : Expr → Expr}, Context frm to C →
      ∀ (a : Expr) (m : Mem), InvertExprProp S ge e a m →
        InvertExprProp S ge e (C a) m := by
  intro frm to C hctx
  induction hctx using Context.rec
    (motive_2 := fun (C : Expr → Exprlist) (_ : Contextlist frm C) =>
      ∀ (a : Expr) (m : Mem), InvertExprProp S ge e a m →
        ¬ ExprlistAllValues (C a)) with
  | ctx_top => exact fun _ _ h => h
  | ctx_deref C ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_field C f ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_rvalof C ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_addrof C ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_unop C op ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_binop_left C op e2 ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_binop_right C op e1 ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h
      cases e1 <;> cases x <;> first | exact True.intro | exact h.elim
  | ctx_cast C ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_seqand C r2 ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_seqor C r2 ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_condition C r2 r3 ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_assign_left C e2 ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_assign_right C e1 ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h
      cases e1 <;> cases x <;> first | exact True.intro | exact h.elim
  | ctx_assignop_left C op e2 tyres ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_assignop_right C op e1 tyres ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h
      cases e1 <;> cases x <;> first | exact True.intro | exact h.elim
  | ctx_postincr C id ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_call_left C el ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_call_right C e1 ty _ ih =>
      intro a m hinv
      have h := ih a m hinv
      simp only []
      cases e1 <;> first | trivial | (intro hall; exact absurd hall h)
  | ctx_builtin C ef tyargs ty _ ih =>
      intro a m hinv
      have h := ih a m hinv
      intro hall
      exact absurd hall h
  | ctx_comma C e2 ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_paren C tycast ty _ ih =>
      intro a m hinv; have h := ih a m hinv; simp only []; revert h
      generalize C a = x; intro h; cases x <;> first | exact True.intro | exact h.elim
  | ctx_list_head C el _ ih =>
      rename_i a m hinv
      have h := ih a m hinv
      simp only []
      intro hall
      cases hx : C a <;> rw [hx] at h hall <;> first | exact hall | exact h.elim
  | ctx_list_tail C e1 _ ih =>
      rename_i a m hinv
      have h := ih a m hinv
      simp only []
      intro hall
      cases e1 <;> first | exact hall | exact h hall

/-- The useful, nonterminal form of `Cstrategy.v`'s `imm_safe_inv`. -/
theorem immSafe_invert {S : ExtSpec} {ge : CGenv} {e : CEnv}
    {k : Kind} {a : Expr} {m : Mem} (h : ImmSafe S ge e k a m)
    (hLoc : ∀ b ofs bf ty, a ≠ .Eloc b ofs bf ty)
    (hVal : ∀ v ty, a ≠ .Eval v ty) : InvertExprProp S ge e a m := by
  cases h
  case imm_safe_val v ty => exact absurd rfl (hVal v ty)
  case imm_safe_loc b ofs bf ty => exact absurd rfl (hLoc b ofs bf ty)
  case imm_safe_lred =>
      rename_i C a a' m' hctx hred
      exact invertExprContext (S := S) hctx a m (lred_invert (S := S) hred)
  case imm_safe_rred =>
      rename_i C a t a' m' hctx hred
      exact invertExprContext (S := S) hctx a m (rred_invert hred)
  case imm_safe_callred =>
      rename_i C a fd args ty hctx hred
      exact invertExprContext (S := S) hctx a m (callred_invert (S := S) hred)

theorem immSafe_binop {S : ExtSpec} {ge : CGenv} {e : CEnv}
    {op : BinaryOperation} {v1 v2 : Val} {ty1 ty2 ty : CType} {m : Mem}
    (h : ImmSafe S ge e .RV
      (.Ebinop op (.Eval v1 ty1) (.Eval v2 ty2) ty) m) :
    ∃ v, semBinaryOperation ge.genvCenv op v1 ty1 v2 ty2 m = some v := by
  exact immSafe_invert h (by simp) (by simp)

theorem immSafe_assign {S : ExtSpec} {ge : CGenv} {e : CEnv}
    {b : Block} {ofs : Ptrofs} {bf : Bitfield} {v2 : Val}
    {ty1 ty2 ty : CType} {m : Mem}
    (h : ImmSafe S ge e .RV
      (.Eassign (.Eloc b ofs bf ty1) (.Eval v2 ty2) ty) m) :
    ∃ v m' v' t, ty = ty1 ∧ semCast v2 ty2 ty1 m = some v ∧
      AssignLoc ge ty1 m b ofs bf v t m' v' := by
  exact immSafe_invert h (by simp) (by simp)

theorem assignopStuckSimulation {S : ExtSpec} {ge : CGenv}
    {f : Function} {C : Expr → Expr} {op : BinaryOperation}
    {l r : Expr} {tyres ty : CType} {k : Cont} {e : CEnv} {m : Mem}
    {b : Block} {ofs : Ptrofs} {bf : Bitfield} {v1 v2 : Val} {t : Trace}
    (hleft : Leftcontext .RV .RV C)
    (hl : EvalSimpleLvalue ge e m l b ofs bf)
    (hderef : DerefLoc ge l.typeof m b ofs bf t v1)
    (hr : EvalSimpleRvalue ge e m r v2)
    (hfail :
      match semBinaryOperation ge.genvCenv op v1 l.typeof v2 r.typeof m with
      | none => True
      | some v3 => match semCast v3 tyres l.typeof m with
        | none => True
        | some v4 => ∀ t2 m' v', ¬ AssignLoc ge l.typeof m b ofs bf v4 t2 m' v')
    (hty : ty = l.typeof) :
    Smallstep.Plus (CompCert.Step S ge)
      (.ExprState f (C (.Eassignop op l r tyres ty)) k e m) t .Stuckstate := by
  subst ty
  have hC := hleft.toContext
  have hs1 := EvalSimpleLvalue.steps (S := S) (f := f) (k := k) hl
    (fun x => C (.Eassignop op x r tyres l.typeof))
    (Cstrategy.Context.compose hC
      (.ctx_assignop_left .LV (fun x => x) op r tyres l.typeof (.ctx_top .LV)))
  have hs2 := EvalSimpleRvalue.steps (S := S) (f := f) (k := k) hr
    (fun x => C (.Eassignop op (.Eloc b ofs bf l.typeof) x tyres l.typeof))
    (Cstrategy.Context.compose hC
      (.ctx_assignop_right .RV (fun x => x) op (.Eloc b ofs bf l.typeof)
        tyres l.typeof (.ctx_top .RV)))
  have h1 : CompCert.Step S ge
      (.ExprState f (C (.Eassignop op (.Eloc b ofs bf l.typeof)
        (.Eval v2 r.typeof) tyres l.typeof)) k e m) t
      (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
        (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m) :=
    .inl (.step_rred C f _ k e m t _ m
      (.red_assignop op b ofs l.typeof bf v2 r.typeof tyres m t v1 hderef) hC)
  have hbinC : Context .RV .RV
      (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)) :=
    Cstrategy.Context.compose hC
      (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
        (.ctx_top .RV))
  cases hbin : semBinaryOperation ge.genvCenv op v1 l.typeof v2 r.typeof m with
  | none =>
      have hnot : ¬ ImmSafe S ge e .RV
          (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) m := by
        intro hsafe
        obtain ⟨v, hv⟩ := immSafe_binop hsafe
        rw [hbin] at hv
        contradiction
      have hstuck : CompCert.Step S ge
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m)
          E0 .Stuckstate :=
        .inl (.step_stuck
          (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof))
          f _ k e m .RV hbinC hnot)
      simpa [E0, List.append_assoc] using
        Smallstep.Plus.starTrans (hs1.trans hs2) (Smallstep.Plus.two h1 hstuck)
  | some v3 =>
      have h2 : CompCert.Step S ge
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Ebinop op (.Eval v1 l.typeof) (.Eval v2 r.typeof) tyres) l.typeof)) k e m) E0
          (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
            (.Eval v3 tyres) l.typeof)) k e m) :=
        .inl (.step_rred
          (fun x => C (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof))
          f _ k e m E0 _ m
          (.red_binop op v1 l.typeof v2 r.typeof tyres m v3 hbin) hbinC)
      cases hcast : semCast v3 tyres l.typeof m with
      | none =>
          have hnot : ¬ ImmSafe S ge e .RV
              (.Eassign (.Eloc b ofs bf l.typeof) (.Eval v3 tyres) l.typeof) m := by
            intro hsafe
            obtain ⟨v, m', v', t', _, hv, _⟩ := immSafe_assign hsafe
            rw [hcast] at hv
            contradiction
          have hstuck : CompCert.Step S ge
              (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
                (.Eval v3 tyres) l.typeof)) k e m) E0 .Stuckstate :=
            .inl (.step_stuck C f _ k e m .RV hC hnot)
          simpa [E0, List.append_assoc] using
            Smallstep.Plus.starTrans (hs1.trans hs2) (Smallstep.Plus.three h1 h2 hstuck)
      | some v4 =>
          have hbad : ∀ t2 m' v', ¬ AssignLoc ge l.typeof m b ofs bf v4 t2 m' v' := by
            simpa [hbin, hcast] using hfail
          have hnot : ¬ ImmSafe S ge e .RV
              (.Eassign (.Eloc b ofs bf l.typeof) (.Eval v3 tyres) l.typeof) m := by
            intro hsafe
            obtain ⟨v, m', v', t', _, hv, ha⟩ := immSafe_assign hsafe
            rw [hcast] at hv
            cases hv
            exact hbad t' m' v' ha
          have hstuck : CompCert.Step S ge
              (.ExprState f (C (.Eassign (.Eloc b ofs bf l.typeof)
                (.Eval v3 tyres) l.typeof)) k e m) E0 .Stuckstate :=
            .inl (.step_stuck C f _ k e m .RV hC hnot)
          simpa [E0, List.append_assoc] using
            Smallstep.Plus.starTrans (hs1.trans hs2) (Smallstep.Plus.three h1 h2 hstuck)

theorem postincrStuckSimulation {S : ExtSpec} {ge : CGenv}
    {f : Function} {C : Expr → Expr} {id : IncrOrDecr}
    {l : Expr} {ty : CType} {k : Cont} {e : CEnv} {m : Mem}
    {b : Block} {ofs : Ptrofs} {bf : Bitfield} {v1 : Val} {t : Trace}
    (hleft : Leftcontext .RV .RV C)
    (hl : EvalSimpleLvalue ge e m l b ofs bf)
    (hderef : DerefLoc ge ty m b ofs bf t v1)
    (hfail :
      match semIncrdecr ge.genvCenv id v1 ty m with
      | none => True
      | some v2 => match semCast v2 (incrdecrType ty) ty m with
        | none => True
        | some v3 => ∀ t2 m' v', ¬ AssignLoc ge l.typeof m b ofs bf v3 t2 m' v')
    (hty : ty = l.typeof) :
    Smallstep.Plus (CompCert.Step S ge)
      (.ExprState f (C (.Epostincr id l ty)) k e m) t .Stuckstate := by
  subst ty
  have hC := hleft.toContext
  have hs := EvalSimpleLvalue.steps (S := S) (f := f) (k := k) hl
    (fun x => C (.Epostincr id x l.typeof))
    (Cstrategy.Context.compose hC
      (.ctx_postincr .LV (fun x => x) id l.typeof (.ctx_top .LV)))
  let op : BinaryOperation := match id with | .Incr => .Oadd | .Decr => .Osub
  have h1 : CompCert.Step S ge
      (.ExprState f (C (.Epostincr id (.Eloc b ofs bf l.typeof) l.typeof)) k e m) t
      (.ExprState f (C (.Ecomma
        (.Eassign (.Eloc b ofs bf l.typeof)
          (.Ebinop op (.Eval v1 l.typeof) (.Eval (.Vint 1) typeInt32s)
            (incrdecrType l.typeof)) l.typeof)
        (.Eval v1 l.typeof) l.typeof)) k e m) := by
    refine .inl (.step_rred C f _ k e m t _ m
      (.red_postincr id b ofs l.typeof bf m t v1 op hderef ?_) hC)
    cases id <;> rfl
  have hbinC : Context .RV .RV (fun x => C (.Ecomma
      (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)
      (.Eval v1 l.typeof) l.typeof)) :=
    Cstrategy.Context.compose hC
      (.ctx_comma .RV _ (.Eval v1 l.typeof) l.typeof
        (.ctx_assign_right .RV (fun x => x) (.Eloc b ofs bf l.typeof) l.typeof
          (.ctx_top .RV)))
  cases hincr : semIncrdecr ge.genvCenv id v1 l.typeof m with
  | none =>
      have hbin : semBinaryOperation ge.genvCenv op v1 l.typeof
          (.Vint 1) typeInt32s m = none := by
        cases id <;> exact hincr
      have hnot : ¬ ImmSafe S ge e .RV
          (.Ebinop op (.Eval v1 l.typeof) (.Eval (.Vint 1) typeInt32s)
            (incrdecrType l.typeof)) m := by
        intro hsafe
        obtain ⟨v, hv⟩ := immSafe_binop hsafe
        rw [hbin] at hv
        contradiction
      have hstuck : CompCert.Step S ge
          (.ExprState f (C (.Ecomma
            (.Eassign (.Eloc b ofs bf l.typeof)
              (.Ebinop op (.Eval v1 l.typeof) (.Eval (.Vint 1) typeInt32s)
                (incrdecrType l.typeof)) l.typeof)
            (.Eval v1 l.typeof) l.typeof)) k e m) E0 .Stuckstate :=
        .inl (.step_stuck
          (fun x => C (.Ecomma
            (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)
            (.Eval v1 l.typeof) l.typeof))
          f _ k e m .RV hbinC hnot)
      simpa [E0, List.append_assoc] using
        Smallstep.Plus.starTrans hs (Smallstep.Plus.two h1 hstuck)
  | some v2 =>
      have hbin : semBinaryOperation ge.genvCenv op v1 l.typeof
          (.Vint 1) typeInt32s m = some v2 := by
        cases id <;> exact hincr
      have h2 : CompCert.Step S ge _ E0 _ :=
        .inl (.step_rred
          (fun x => C (.Ecomma
            (.Eassign (.Eloc b ofs bf l.typeof) x l.typeof)
            (.Eval v1 l.typeof) l.typeof))
          f _ k e m E0 _ m
          (.red_binop op v1 l.typeof (.Vint 1) typeInt32s
            (incrdecrType l.typeof) m v2 hbin) hbinC)
      have hassignC : Context .RV .RV
          (fun x => C (.Ecomma x (.Eval v1 l.typeof) l.typeof)) :=
        Cstrategy.Context.compose hC
          (.ctx_comma .RV (fun x => x) (.Eval v1 l.typeof) l.typeof (.ctx_top .RV))
      cases hcast : semCast v2 (incrdecrType l.typeof) l.typeof m with
      | none =>
          have hnot : ¬ ImmSafe S ge e .RV
              (.Eassign (.Eloc b ofs bf l.typeof)
                (.Eval v2 (incrdecrType l.typeof)) l.typeof) m := by
            intro hsafe
            obtain ⟨v, m', v', t', _, hv, _⟩ := immSafe_assign hsafe
            rw [hcast] at hv
            contradiction
          have hstuck : CompCert.Step S ge
              (.ExprState f (C (.Ecomma
                (.Eassign (.Eloc b ofs bf l.typeof)
                  (.Eval v2 (incrdecrType l.typeof)) l.typeof)
                (.Eval v1 l.typeof) l.typeof)) k e m) E0 .Stuckstate :=
            .inl (.step_stuck
              (fun x => C (.Ecomma x (.Eval v1 l.typeof) l.typeof))
              f _ k e m .RV hassignC hnot)
          simpa [E0, List.append_assoc] using
            Smallstep.Plus.starTrans hs (Smallstep.Plus.three h1 h2 hstuck)
      | some v3 =>
          have hbad : ∀ t2 m' v', ¬ AssignLoc ge l.typeof m b ofs bf v3 t2 m' v' := by
            simpa [hincr, hcast] using hfail
          have hnot : ¬ ImmSafe S ge e .RV
              (.Eassign (.Eloc b ofs bf l.typeof)
                (.Eval v2 (incrdecrType l.typeof)) l.typeof) m := by
            intro hsafe
            obtain ⟨v, m', v', t', _, hv, ha⟩ := immSafe_assign hsafe
            rw [hcast] at hv
            cases hv
            exact hbad t' m' v' ha
          have hstuck : CompCert.Step S ge
              (.ExprState f (C (.Ecomma
                (.Eassign (.Eloc b ofs bf l.typeof)
                  (.Eval v2 (incrdecrType l.typeof)) l.typeof)
                (.Eval v1 l.typeof) l.typeof)) k e m) E0 .Stuckstate :=
            .inl (.step_stuck
              (fun x => C (.Ecomma x (.Eval v1 l.typeof) l.typeof))
              f _ k e m .RV hassignC hnot)
          simpa [E0, List.append_assoc] using
            Smallstep.Plus.starTrans hs (Smallstep.Plus.three h1 h2 hstuck)

/-- Every deterministic expression step is simulated by a nonempty sequence
of steps of the nondeterministic C semantics, including the two failure
transitions to `Stuckstate`. -/
theorem estepSimulation {S : ExtSpec} {ge : CGenv} {s1 s2 : CState} {t : Trace}
    (h : Cstrategy.Estep S ge s1 t s2) :
    Smallstep.Plus (CompCert.Step S ge) s1 t s2 := by
  by_cases hnon : s2 ≠ .Stuckstate
  · exact Cstrategy.estepSimulationNonstuck h hnon
  · have heq : s2 = .Stuckstate := by
      apply Classical.byContradiction
      exact hnon
    subst s2
    cases h with
    | step_assignop_stuck f C op l r tyres ty k e m b ofs bf v1 v2 t
        hleft hl hderef hr hfail hty =>
        exact assignopStuckSimulation hleft hl hderef hr hfail hty
    | step_postincr_stuck f C id l ty k e m b ofs bf v1 t
        hleft hl hderef hfail hty =>
        exact postincrStuckSimulation hleft hl hderef hfail hty

/-- Full strategy-step simulation; statement steps are already Csem steps. -/
theorem stepSimulation {S : ExtSpec} {ge : CGenv} {s1 s2 : CState} {t : Trace}
    (h : Cstrategy.Step S ge s1 t s2) :
    Smallstep.Plus (CompCert.Step S ge) s1 t s2 := by
  rcases h with h | h
  · exact estepSimulation h
  · exact Smallstep.Plus.one (.inr h)

end CstrategyStuckProof
end CompCert
