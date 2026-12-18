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
from 2026-11-04 to 2026-11-13 (dates of the history of this file in the development repository).
It is distributed solely under LGPL-2.1-or-later; the INRIA Non-Commercial License Agreement named in the
original notice does not apply. LGPL-2.1-or-later: the GNU Lesser General Public License, version 2.1 or (at
your option) any later version, compcert-port/COPYING.LGPL-2.1 of this package (NOTICE).
This comment was added by tools/release/export.sh on 2026-12-14.
-/
import SafeCompCert.CsemDirect.Bigstep.Contexts
import SafeCompCert.CsemDirect.Bigstep.ContIndep

/-!
# Big-step to small-step: `bigstep_to_steps`

Port of CompCert 3.17 `cfrontend/Cstrategy.v` (LGPL), section `BIGSTEP`, Coq lines
2174–2650: a terminating big-step derivation yields a sequence of small steps of the
port's deterministic strategy `CompCert.Cstrategy.Step S ge` with the same trace.

Coq proves one mutual lemma `bigstep_to_steps` by the combined induction scheme
`bigstep_induction` and projects the five lemmas out of it.  Here the five lemmas are
mutually recursive theorems, by structural recursion on the derivation (one `match` arm
per constructor, the same case split as the Coq script), and `bigstep_to_steps` is their
conjunction.

| Coq | Lean |
|---|---|
| `eval_expression_to_steps` | `eval_expression_to_steps` |
| `eval_expr_to_steps` | `eval_expr_to_steps` |
| `eval_exprlist_to_steps` | `eval_exprlist_to_steps` |
| `exec_stmt_to_steps` | `exec_stmt_to_steps` |
| `eval_funcall_to_steps` | `eval_funcall_to_steps` |
| `bigstep_to_steps` | `bigstep_to_steps` |
| `star step ge` | `Smallstep.Star (Cstrategy.Step S ge)` |
| `left; eapply step_X` / `right; eapply step_X` | `Or.inl (Cstrategy.Estep.step_X ..)` / `Or.inr (Sstep.step_X ..)` |
| `is_call_cont k` | `isCallCont k = true` |

The strategy's small-step relation is the port's, unchanged: `Cstrategy.Step S ge =
Cstrategy.Estep S ge ∨ Sstep S ge` (Coq: `step = estep \/ sstep`, with Csem's `sstep`).
The port's `Cstrategy.Estep` has the constructors of Coq's `Cstrategy.estep` with the same
names, and the port's `Leftcontext` those of Coq's `leftcontext`; no other mapping is
needed.

## What these statements are for

They state that **a** terminating strategy run exists (Coq's `bigstep_to_steps` direction):
they serve run existence — may-termination (`_returns` statements, plan milestone M7) and the
"a run exists" side of non-vacuity — and are used at call level by `Bigstep/Returns.lean`
(`csem_call_returns_of_evalFuncall`, `fun_returns_of_bigstep`).  They are **not** a basis for
the partial-correctness / safety WP of M4: partial correctness and safety quantify over
*every* run, including non-terminating ones, which a big-step derivation cannot express; that
WP must reason on small steps with step-indexed safety.  Within it, these lemmas can still be
used as derived "a run exists" rules for goto-free leaves (see the coverage note of
`Bigstep/Defs.lean`: no rule for `Slabel`/`Sgoto`/`Ebuiltin`).

Shapes: each statement starts from an arbitrary small-step state —
`ExprState f (C a) k e m` with `C` a left context (expressions), `State f s k e m`
(statements, ending in a state described by `OutcomeStateMatch`), `Callstate fd args k m`
with `k` a call continuation (calls) — with `k`, `f` and `C` universally quantified.
-/

namespace SafeCompCert
namespace CsemDirect
namespace Bigstep

open CompCert
open CompCert.Cstrategy (Simple SimpleList Leftcontext Leftcontextlist ExprlistAppend
  EvalSimpleRvalue EvalSimpleLvalue EvalSimpleList)

variable {S : ExtSpec} {ge : CGenv}

/-- An expression step of the strategy. -/
private theorem es {s s' : CState} {t : Trace} (h : Cstrategy.Estep S ge s t s') :
    Cstrategy.Step S ge s t s' := Or.inl h

/-- A statement, call or return step (shared with `Csem`). -/
private theorem ss {s s' : CState} {t : Trace} (h : Sstep S ge s t s') :
    Cstrategy.Step S ge s t s' := Or.inr h

private theorem lc1 {K : Kind} {C : Expr → Expr} (hC : Leftcontext K .RV C)
    {k1 : Kind} {C1 : Expr → Expr} (h1 : Leftcontext k1 K C1) :
    Leftcontext k1 .RV (fun x => C (C1 x)) :=
  leftcontext_compose hC h1

mutual

/-- CompCert's `eval_expression_to_steps`: a big-step evaluation of an expression is a
    strategy execution from `ExprState f a k e m` to the value. -/
theorem eval_expression_to_steps {e : CEnv} {m : Mem} {a : Expr} {t : Trace} {m' : Mem}
    {v : Val} :
    EvalExpression S ge e m a t m' v → ∀ (f : Function) (k : Cont),
    Smallstep.Star (Cstrategy.Step S ge) (.ExprState f a k e m) t
      (.ExprState f (.Eval v a.typeof) k e m')
  | .eval_expression_intro _ _ _ _ _ a' _ h hv => by
      intro f k
      obtain ⟨_, hty, hst⟩ := eval_expr_to_steps h (fun x => x) f k (.lctx_top .RV)
      have hv' := hv
      cases hv with
      | esr_val =>
          show Smallstep.Star _ _ t (CState.ExprState f (Expr.Eval _ a.typeof) k e _)
          rw [← hty]
          exact hst
      | _ =>
          exact star_right0 hst (es (.step_expr _ _ _ _ _ _ _ hv' trivial hty.symm))

/-- CompCert's `eval_expr_to_steps`: the big-step evaluation of the effectful parts of `a`
    (in position `K`), put in a left context `C`, is a strategy execution; the resulting
    expression `a'` is simple and has the type of `a`. -/
theorem eval_expr_to_steps {e : CEnv} {m : Mem} {K : Kind} {a : Expr} {t : Trace}
    {m' : Mem} {a' : Expr} :
    EvalExpr S ge e m K a t m' a' → ∀ (C : Expr → Expr) (f : Function) (k : Cont),
    Leftcontext K .RV C →
    Simple a' = true ∧ a'.typeof = a.typeof ∧
      Smallstep.Star (Cstrategy.Step S ge) (.ExprState f (C a) k e m) t
        (.ExprState f (C a') k e m')
  | .eval_val .., C, f, k, _ => ⟨by simp [Simple], rfl, .refl _⟩
  | .eval_var .., C, f, k, _ => ⟨by simp [Simple], rfl, .refl _⟩
  | .eval_field _ _ _ _ _ _ fld ty h, C, f, k, hC => by
      obtain ⟨hs, _, hst⟩ := eval_expr_to_steps h (fun x => C (.Efield x fld ty)) f k
        (lc1 hC (.lctx_field _ _ fld ty (.lctx_top .RV)))
      exact ⟨by simpa [Simple] using hs, rfl, hst⟩
  | .eval_valof _ _ _ _ _ _ ty hvol h, C, f, k, hC => by
      obtain ⟨hs, hty, hst⟩ := eval_expr_to_steps h (fun x => C (.Evalof x ty)) f k
        (lc1 hC (.lctx_rvalof _ _ ty (.lctx_top .LV)))
      exact ⟨by simp [Simple, hs, hty, hvol], rfl, hst⟩
  | .eval_valof_volatile _ _ _ _ _ _ ty _ _ _ _ _ hvol h hl hd hty, C, f, k, hC => by
      obtain ⟨_, hty', hst⟩ := eval_expr_to_steps h (fun x => C (.Evalof x ty)) f k
        (lc1 hC (.lctx_rvalof _ _ ty (.lctx_top .LV)))
      subst hty
      refine ⟨by simp [Simple], rfl, star_trace (Smallstep.Star.right hst
        (es (.step_rvalof_volatile _ _ _ _ _ _ _ _ _ _ _ _ hC hl hd hty'.symm hvol))) rfl⟩
  | .eval_deref _ _ _ _ _ _ ty h, C, f, k, hC => by
      obtain ⟨hs, _, hst⟩ := eval_expr_to_steps h (fun x => C (.Ederef x ty)) f k
        (lc1 hC (.lctx_deref _ _ ty (.lctx_top .RV)))
      exact ⟨by simpa [Simple] using hs, rfl, hst⟩
  | .eval_addrof _ _ _ _ _ _ ty h, C, f, k, hC => by
      obtain ⟨hs, _, hst⟩ := eval_expr_to_steps h (fun x => C (.Eaddrof x ty)) f k
        (lc1 hC (.lctx_addrof _ _ ty (.lctx_top .LV)))
      exact ⟨by simpa [Simple] using hs, rfl, hst⟩
  | .eval_unop _ _ _ _ _ _ op ty h, C, f, k, hC => by
      obtain ⟨hs, _, hst⟩ := eval_expr_to_steps h (fun x => C (.Eunop op x ty)) f k
        (lc1 hC (.lctx_unop _ _ op ty (.lctx_top .RV)))
      exact ⟨by simpa [Simple] using hs, rfl, hst⟩
  | .eval_binop _ _ _ _ _ a1' a2 _ _ _ op ty h1 h2, C, f, k, hC => by
      obtain ⟨hs1, _, hst1⟩ := eval_expr_to_steps h1 (fun x => C (.Ebinop op x a2 ty)) f k
        (lc1 hC (.lctx_binop_left _ _ op a2 ty (.lctx_top .RV)))
      obtain ⟨hs2, _, hst2⟩ := eval_expr_to_steps h2 (fun x => C (.Ebinop op a1' x ty)) f k
        (lc1 hC (.lctx_binop_right _ _ op a1' ty hs1 (.lctx_top .RV)))
      exact ⟨by simp [Simple, hs1, hs2], rfl, hst1.trans hst2⟩
  | .eval_cast _ _ _ _ _ _ ty h, C, f, k, hC => by
      obtain ⟨hs, _, hst⟩ := eval_expr_to_steps h (fun x => C (.Ecast x ty)) f k
        (lc1 hC (.lctx_cast _ _ ty (.lctx_top .RV)))
      exact ⟨by simpa [Simple] using hs, rfl, hst⟩
  | .eval_seqand_true _ _ _ a2 ty _ _ _ _ _ _ _ _ _ h1 hv1 hb h2 hv2 hc, C, f, k, hC => by
      obtain ⟨_, hty1, hst1⟩ := eval_expr_to_steps h1 (fun x => C (.Eseqand x a2 ty)) f k
        (lc1 hC (.lctx_seqand _ _ a2 ty (.lctx_top .RV)))
      obtain ⟨_, hty2, hst2⟩ := eval_expr_to_steps h2 (fun x => C (.Eparen x typeBool ty))
        f k (lc1 hC (.lctx_paren _ _ typeBool ty (.lctx_top .RV)))
      rw [← hty1] at hb
      rw [← hty2] at hc
      exact ⟨by simp [Simple], rfl, hst1.trans (star_left0
        (es (.step_seqand_true _ _ _ _ _ _ _ _ _ hC hv1 hb))
        (star_right0 hst2 (es (.step_paren _ _ _ _ _ _ _ _ _ _ hC hv2 hc))))⟩
  | .eval_seqand_false _ _ _ a2 ty _ _ _ _ h1 hv1 hb, C, f, k, hC => by
      obtain ⟨_, hty1, hst1⟩ := eval_expr_to_steps h1 (fun x => C (.Eseqand x a2 ty)) f k
        (lc1 hC (.lctx_seqand _ _ a2 ty (.lctx_top .RV)))
      rw [← hty1] at hb
      exact ⟨by simp [Simple], rfl,
        star_right0 hst1 (es (.step_seqand_false _ _ _ _ _ _ _ _ _ hC hv1 hb))⟩
  | .eval_seqor_false _ _ _ a2 ty _ _ _ _ _ _ _ _ _ h1 hv1 hb h2 hv2 hc, C, f, k, hC => by
      obtain ⟨_, hty1, hst1⟩ := eval_expr_to_steps h1 (fun x => C (.Eseqor x a2 ty)) f k
        (lc1 hC (.lctx_seqor _ _ a2 ty (.lctx_top .RV)))
      obtain ⟨_, hty2, hst2⟩ := eval_expr_to_steps h2 (fun x => C (.Eparen x typeBool ty))
        f k (lc1 hC (.lctx_paren _ _ typeBool ty (.lctx_top .RV)))
      rw [← hty1] at hb
      rw [← hty2] at hc
      exact ⟨by simp [Simple], rfl, hst1.trans (star_left0
        (es (.step_seqor_false _ _ _ _ _ _ _ _ _ hC hv1 hb))
        (star_right0 hst2 (es (.step_paren _ _ _ _ _ _ _ _ _ _ hC hv2 hc))))⟩
  | .eval_seqor_true _ _ _ a2 ty _ _ _ _ h1 hv1 hb, C, f, k, hC => by
      obtain ⟨_, hty1, hst1⟩ := eval_expr_to_steps h1 (fun x => C (.Eseqor x a2 ty)) f k
        (lc1 hC (.lctx_seqor _ _ a2 ty (.lctx_top .RV)))
      rw [← hty1] at hb
      exact ⟨by simp [Simple], rfl,
        star_right0 hst1 (es (.step_seqor_true _ _ _ _ _ _ _ _ _ hC hv1 hb))⟩
  | .eval_condition _ _ _ a2 a3 ty _ _ _ _ _ _ _ _ b _ h1 hv1 hb h2 hv' hc, C, f, k, hC => by
      obtain ⟨_, hty1, hst1⟩ := eval_expr_to_steps h1
        (fun x => C (.Econdition x a2 a3 ty)) f k
        (lc1 hC (.lctx_condition _ _ a2 a3 ty (.lctx_top .RV)))
      obtain ⟨_, hty2, hst2⟩ := eval_expr_to_steps h2 (fun x => C (.Eparen x ty ty))
        f k (lc1 hC (.lctx_paren _ _ ty ty (.lctx_top .RV)))
      rw [← hty1] at hb
      rw [← hty2] at hc
      exact ⟨by simp [Simple], rfl, hst1.trans (star_left0
        (es (.step_condition _ _ _ _ _ _ _ _ _ _ b hC hv1 hb))
        (star_right0 hst2 (es (.step_paren _ _ _ _ _ _ _ _ _ _ hC hv' hc))))⟩
  | .eval_sizeof .., C, f, k, _ => ⟨by simp [Simple], rfl, .refl _⟩
  | .eval_alignof .., C, f, k, _ => ⟨by simp [Simple], rfl, .refl _⟩
  | .eval_assign _ _ _ r ty _ _ l' _ _ _ _ _ _ _ _ _ _ _ h1 h2 hl hr hc ha hty,
      C, f, k, hC => by
      obtain ⟨hs1, hty1, hst1⟩ := eval_expr_to_steps h1 (fun x => C (.Eassign x r ty)) f k
        (lc1 hC (.lctx_assign_left _ _ r ty (.lctx_top .LV)))
      obtain ⟨_, hty2, hst2⟩ := eval_expr_to_steps h2 (fun x => C (.Eassign l' x ty)) f k
        (lc1 hC (.lctx_assign_right _ _ l' ty hs1 (.lctx_top .RV)))
      rw [← hty1, ← hty2] at hc
      rw [← hty1] at ha hty
      exact ⟨by simp [Simple], rfl, star_trace (hst1.trans (Smallstep.Star.right hst2
        (es (.step_assign _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC hl hr hc ha hty))))
        (by simp)⟩
  | .eval_assignop _ _ op _ r tyres ty _ _ l' _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h1 h2 hl hd hr hbin hc ha hty, C, f, k, hC => by
      obtain ⟨hs1, hty1, hst1⟩ := eval_expr_to_steps h1
        (fun x => C (.Eassignop op x r tyres ty)) f k
        (lc1 hC (.lctx_assignop_left _ _ op r tyres ty (.lctx_top .LV)))
      obtain ⟨_, hty2, hst2⟩ := eval_expr_to_steps h2
        (fun x => C (.Eassignop op l' x tyres ty)) f k
        (lc1 hC (.lctx_assignop_right _ _ op l' tyres ty hs1 (.lctx_top .RV)))
      rw [← hty1, ← hty2] at hbin
      rw [← hty1] at hd hc ha hty
      exact ⟨by simp [Simple], rfl, star_trace (hst1.trans (Smallstep.Star.right hst2
        (es (.step_assignop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          hC hl hd hr hbin hc ha hty rfl)))) (by simp)⟩
  | .eval_postincr _ _ id _ ty _ _ _ _ _ _ _ _ _ _ _ _ _ h1 hl hd hi hc ha hty,
      C, f, k, hC => by
      obtain ⟨_, hty1, hst1⟩ := eval_expr_to_steps h1 (fun x => C (.Epostincr id x ty)) f k
        (lc1 hC (.lctx_postincr _ _ id ty (.lctx_top .LV)))
      rw [← hty1] at hty
      exact ⟨by simp [Simple], rfl, star_trace (Smallstep.Star.right hst1
        (es (.step_postincr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          hC hl hd hi hc ha hty rfl))) (by simp)⟩
  | .eval_comma _ _ _ r2 ty _ _ _ _ _ _ _ h1 hv1 h2 hty, C, f, k, hC => by
      obtain ⟨_, _, hst1⟩ := eval_expr_to_steps h1 (fun x => C (.Ecomma x r2 ty)) f k
        (lc1 hC (.lctx_comma _ _ r2 ty (.lctx_top .RV)))
      obtain ⟨hs2, hty2, hst2⟩ := eval_expr_to_steps h2 C f k hC
      exact ⟨hs2, hty2.trans hty.symm, hst1.trans (star_left0
        (es (.step_comma _ _ _ _ _ _ _ _ _ hC hv1 hty)) hst2)⟩
  | .eval_call _ _ _ rargs ty _ _ rf' _ _ _ _ _ _ _ _ _ _ _ _
      h1 h2 hvf hargs hclass hfind htype h3, C, f, k, hC => by
      obtain ⟨hs1, hty1, hst1⟩ := eval_expr_to_steps h1 (fun x => C (.Ecall x rargs ty)) f k
        (lc1 hC (.lctx_call_left _ _ rargs ty (.lctx_top .RV)))
      obtain ⟨_, hst2⟩ := eval_exprlist_to_steps h2 rf' .Enil ty C f k hC hs1 rfl
      rw [← hty1] at hclass
      have hcall := eval_funcall_to_steps h3 (.Kcall f e C ty k) rfl
      exact ⟨by simp [Simple], rfl, star_trace (hst1.trans (hst2.trans (star_left0
        (es (.step_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC hclass hvf hargs hfind htype))
        (star_right0 hcall (ss (.step_returnstate _ _ _ _ _ _ _)))))) (by simp)⟩

/-- CompCert's `eval_exprlist_to_steps`: the big-step evaluation of the effectful parts of
    the arguments `al` of a call whose function expression `a1` and first arguments `al2`
    are already simple is a strategy execution. -/
theorem eval_exprlist_to_steps {e : CEnv} {m : Mem} {al : Exprlist} {t : Trace}
    {m' : Mem} {al' : Exprlist} :
    EvalExprlist S ge e m al t m' al' → ∀ (a1 : Expr) (al2 : Exprlist) (ty : CType)
    (C : Expr → Expr) (f : Function) (k : Cont),
    Leftcontext .RV .RV C → Simple a1 = true → SimpleList al2 = true →
    SimpleList al' = true ∧
      Smallstep.Star (Cstrategy.Step S ge)
        (.ExprState f (C (.Ecall a1 (ExprlistAppend al2 al) ty)) k e m) t
        (.ExprState f (C (.Ecall a1 (ExprlistAppend al2 al') ty)) k e m')
  | .eval_nil .., _, _, _, _, _, _, _, _, _ => ⟨by simp [SimpleList], .refl _⟩
  | .eval_cons _ _ _ al _ _ a1' _ _ _ h1 h2, rf, al2, ty, C, f, k, hC, hrf, hal2 => by
      obtain ⟨hs1, _, hst1⟩ := eval_expr_to_steps h1
        (fun x => C (.Ecall rf (ExprlistAppend al2 (.Econs x al)) ty)) f k
        (lc1 hC (.lctx_call_right _ _ rf ty hrf (exprlist_app_leftcontext al2 al hal2)))
      obtain ⟨hs2, hst2⟩ := eval_exprlist_to_steps h2 rf (ExprlistAppend al2 (.Econs a1' .Enil))
        ty C f k hC hrf (by simp [exprlist_app_simple, SimpleList, hal2, hs1])
      simp only [Cstrategy.exprlistAppend_assoc, ExprlistAppend] at hst2
      exact ⟨by simp [SimpleList, hs1, hs2], hst1.trans hst2⟩

/-- CompCert's `exec_stmt_to_steps`: a big-step execution of a statement is a strategy
    execution from `State f s k e m` to a state matching the outcome. -/
theorem exec_stmt_to_steps {e : CEnv} {m : Mem} {s : Statement} {t : Trace} {m' : Mem}
    {out : Outcome} :
    ExecStmt S ge e m s t m' out → ∀ (f : Function) (k : Cont),
    ∃ S', Smallstep.Star (Cstrategy.Step S ge) (.State f s k e m) t S' ∧
      OutcomeStateMatch e m' f k out S'
  | .exec_Sskip .., f, k => ⟨_, .refl _, .normal⟩
  | .exec_Sdo _ _ a _ _ _ h, f, k =>
      ⟨_, star_left0 (ss (.step_do_1 _ _ _ _ _))
        (star_right0 (eval_expression_to_steps h f (.Kdo k)) (ss (.step_do_2 _ _ _ _ _ _))),
        .normal⟩
  | .exec_Sseq_1 _ _ _ s2 _ _ _ _ _ h1 h2, f, k => by
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps h1 f (.Kseq s2 k)
      obtain ⟨S2, A2, B2⟩ := exec_stmt_to_steps h2 f k
      cases B1
      exact ⟨S2, star_left0 (ss (.step_seq _ _ _ _ _ _))
        (A1.trans (star_left0 (ss (.step_skip_seq _ _ _ _ _)) A2)), B2⟩
  | .exec_Sseq_2 _ _ s1 s2 _ m1 out h1 hne, f, k => by
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps h1 f (.Kseq s2 k)
      obtain ⟨S2, A2, B2⟩ : ∃ S2, Smallstep.Star (Cstrategy.Step S ge) S1 E0 S2 ∧
          OutcomeStateMatch e m1 f k out S2 := by
        cases B1 with
        | normal => exact absurd rfl hne
        | «break» => exact ⟨_, Smallstep.Star.one (ss (.step_break_seq _ _ _ _ _)), .break⟩
        | «continue» => exact ⟨_, Smallstep.Star.one (ss (.step_continue_seq _ _ _ _ _)), .continue⟩
        | return_none k' hk => exact ⟨_, .refl _, .return_none k' hk⟩
        | return_some v ty k' hk => exact ⟨_, .refl _, .return_some v ty k' hk⟩
      exact ⟨S2, star_left0 (ss (.step_seq _ _ _ _ _ _)) (star_e0 A1 A2), B2⟩
  | .exec_Sifthenelse _ _ a s1 s2 _ _ _ _ _ _ _ h1 hb h2, f, k => by
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps h2 f k
      exact ⟨S1, star_left0 (ss (.step_ifthenelse_1 _ _ _ _ _ _ _))
        ((eval_expression_to_steps h1 f (.Kifthenelse s1 s2 k)).trans
          (star_left0 (ss (.step_ifthenelse_2 _ _ _ _ _ _ _ _ _ hb)) A1)), B1⟩
  | .exec_Sreturn_none .., f, k => ⟨_, .refl _, .return_none k rfl⟩
  | .exec_Sreturn_some _ _ a _ _ v h, f, k =>
      ⟨_, star_left0 (ss (.step_return_1 _ _ _ _ _))
        (eval_expression_to_steps h f (.Kreturn k)), .return_some v a.typeof k rfl⟩
  | .exec_Sbreak .., f, k => ⟨_, .refl _, .break⟩
  | .exec_Scontinue .., f, k => ⟨_, .refl _, .continue⟩
  | .exec_Swhile_false _ _ a s _ _ _ h hb, f, k =>
      ⟨_, star_left0 (ss (.step_while _ _ _ _ _ _))
        (star_right0 (eval_expression_to_steps h f (.Kwhile1 a s k))
          (ss (.step_while_false _ _ _ _ _ _ _ _ hb))), .normal⟩
  | .exec_Swhile_stop _ _ a s _ _ _ _ m2 _ out h1 hb h2 hbr, f, k => by
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps h2 f (.Kwhile2 a s k)
      obtain ⟨S2, A2, B2⟩ : ∃ S2, Smallstep.Star (Cstrategy.Step S ge) S1 E0 S2 ∧
          OutcomeStateMatch e m2 f k out S2 := by
        cases hbr with
        | «break» =>
            cases B1
            exact ⟨_, Smallstep.Star.one (ss (.step_break_while _ _ _ _ _ _)), .normal⟩
        | «return» ov =>
            cases B1 with
            | return_none k' hk => exact ⟨_, .refl _, .return_none k' hk⟩
            | return_some v ty k' hk => exact ⟨_, .refl _, .return_some v ty k' hk⟩
      exact ⟨S2, star_left0 (ss (.step_while _ _ _ _ _ _))
        ((eval_expression_to_steps h1 f (.Kwhile1 a s k)).trans
          (star_left0 (ss (.step_while_true _ _ _ _ _ _ _ _ hb)) (star_e0 A1 A2))), B2⟩
  | .exec_Swhile_loop _ _ a s _ _ _ _ m2 _ _ _ _ h1 hb h2 hnc h3, f, k => by
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps h2 f (.Kwhile2 a s k)
      obtain ⟨S2, A2, B2⟩ := exec_stmt_to_steps h3 f k
      have hskip : Cstrategy.Step S ge S1 E0 (.State f (.Swhile a s) k e m2) := by
        cases hnc <;> cases B1
        · exact ss (.step_skip_or_continue_while _ _ _ _ _ _ _ (.inl rfl))
        · exact ss (.step_skip_or_continue_while _ _ _ _ _ _ _ (.inr rfl))
      exact ⟨S2, star_trace (star_left0 (ss (.step_while _ _ _ _ _ _))
        ((eval_expression_to_steps h1 f (.Kwhile1 a s k)).trans
          (star_left0 (ss (.step_while_true _ _ _ _ _ _ _ _ hb))
            (A1.trans (star_left0 hskip A2)))))
        (by simp), B2⟩
  | .exec_Sdowhile_false _ _ s a _ m1 _ _ _ _ h1 hnc h2 hb, f, k => by
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps h1 f (.Kdowhile1 a s k)
      have hskip : Cstrategy.Step S ge S1 E0 (.ExprState f a (.Kdowhile2 a s k) e m1) := by
        cases hnc <;> cases B1
        · exact ss (.step_skip_or_continue_dowhile _ _ _ _ _ _ _ (.inl rfl))
        · exact ss (.step_skip_or_continue_dowhile _ _ _ _ _ _ _ (.inr rfl))
      exact ⟨_, star_left0 (ss (.step_dowhile _ _ _ _ _ _))
        (A1.trans (star_left0 hskip
          (star_right0 (eval_expression_to_steps h2 f (.Kdowhile2 a s k))
            (ss (.step_dowhile_false _ _ _ _ _ _ _ _ hb))))), .normal⟩
  | .exec_Sdowhile_stop _ _ s a _ m1 _ out h1 hbr, f, k => by
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps h1 f (.Kdowhile1 a s k)
      obtain ⟨S2, A2, B2⟩ : ∃ S2, Smallstep.Star (Cstrategy.Step S ge) S1 E0 S2 ∧
          OutcomeStateMatch e m1 f k out S2 := by
        cases hbr with
        | «break» =>
            cases B1
            exact ⟨_, Smallstep.Star.one (ss (.step_break_dowhile _ _ _ _ _ _)), .normal⟩
        | «return» ov =>
            cases B1 with
            | return_none k' hk => exact ⟨_, .refl _, .return_none k' hk⟩
            | return_some v ty k' hk => exact ⟨_, .refl _, .return_some v ty k' hk⟩
      exact ⟨S2, star_left0 (ss (.step_dowhile _ _ _ _ _ _)) (star_e0 A1 A2), B2⟩
  | .exec_Sdowhile_loop _ _ s a _ m1 _ _ _ _ _ _ _ h1 hnc h2 hb h3, f, k => by
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps h1 f (.Kdowhile1 a s k)
      obtain ⟨S3, A3, B3⟩ := exec_stmt_to_steps h3 f k
      have hskip : Cstrategy.Step S ge S1 E0 (.ExprState f a (.Kdowhile2 a s k) e m1) := by
        cases hnc <;> cases B1
        · exact ss (.step_skip_or_continue_dowhile _ _ _ _ _ _ _ (.inl rfl))
        · exact ss (.step_skip_or_continue_dowhile _ _ _ _ _ _ _ (.inr rfl))
      exact ⟨S3, star_trace (star_left0 (ss (.step_dowhile _ _ _ _ _ _))
        (A1.trans (star_left0 hskip
          ((eval_expression_to_steps h2 f (.Kdowhile2 a s k)).trans
            (star_left0 (ss (.step_dowhile_true _ _ _ _ _ _ _ _ hb)) A3)))))
        (by simp), B3⟩
  | .exec_Sfor_start _ _ s a1 a2 a3 _ _ _ _ _ h1 h2, f, k => by
      obtain ⟨S2, A2, B2⟩ := exec_stmt_to_steps h2 f k
      by_cases ha1 : a1 = .Sskip
      · subst ha1
        cases h1
        exact ⟨S2, star_trace A2 (by simp [E0]), B2⟩
      · obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps h1 f (.Kseq (.Sfor .Sskip a2 a3 s) k)
        cases B1
        exact ⟨S2, star_left0 (ss (.step_for_start _ _ _ _ _ _ _ _ ha1))
          (A1.trans (star_left0 (ss (.step_skip_seq _ _ _ _ _)) A2)), B2⟩
  | .exec_Sfor_false _ _ s a2 a3 _ _ _ h hb, f, k =>
      ⟨_, star_left0 (ss (.step_for _ _ _ _ _ _ _))
        (star_right0 (eval_expression_to_steps h f (.Kfor2 a2 a3 s k))
          (ss (.step_for_false _ _ _ _ _ _ _ _ _ hb))), .normal⟩
  | .exec_Sfor_stop _ _ s a2 a3 _ _ _ _ m2 _ out h1 hb h2 hbr, f, k => by
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps h2 f (.Kfor3 a2 a3 s k)
      obtain ⟨S2, A2, B2⟩ : ∃ S2, Smallstep.Star (Cstrategy.Step S ge) S1 E0 S2 ∧
          OutcomeStateMatch e m2 f k out S2 := by
        cases hbr with
        | «break» =>
            cases B1
            exact ⟨_, Smallstep.Star.one (ss (.step_break_for3 _ _ _ _ _ _ _)), .normal⟩
        | «return» ov =>
            cases B1 with
            | return_none k' hk => exact ⟨_, .refl _, .return_none k' hk⟩
            | return_some v ty k' hk => exact ⟨_, .refl _, .return_some v ty k' hk⟩
      exact ⟨S2, star_left0 (ss (.step_for _ _ _ _ _ _ _))
        ((eval_expression_to_steps h1 f (.Kfor2 a2 a3 s k)).trans
          (star_left0 (ss (.step_for_true _ _ _ _ _ _ _ _ _ hb)) (star_e0 A1 A2))), B2⟩
  | .exec_Sfor_loop _ _ s a2 a3 _ _ _ _ m2 _ _ _ _ _ _ h1 hb h2 hnc h3 h4, f, k => by
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps h2 f (.Kfor3 a2 a3 s k)
      obtain ⟨S2, A2, B2⟩ := exec_stmt_to_steps h3 f (.Kfor4 a2 a3 s k)
      obtain ⟨S3, A3, B3⟩ := exec_stmt_to_steps h4 f k
      cases B2
      have hskip : Cstrategy.Step S ge S1 E0 (.State f a3 (.Kfor4 a2 a3 s k) e m2) := by
        cases hnc <;> cases B1
        · exact ss (.step_skip_or_continue_for3 _ _ _ _ _ _ _ _ (.inl rfl))
        · exact ss (.step_skip_or_continue_for3 _ _ _ _ _ _ _ _ (.inr rfl))
      exact ⟨S3, star_trace (star_left0 (ss (.step_for _ _ _ _ _ _ _))
        ((eval_expression_to_steps h1 f (.Kfor2 a2 a3 s k)).trans
          (star_left0 (ss (.step_for_true _ _ _ _ _ _ _ _ _ hb))
            (A1.trans (star_left0 hskip
              (A2.trans (star_left0 (ss (.step_skip_for4 _ _ _ _ _ _ _)) A3)))))))
        (by simp), B3⟩
  | .exec_Sswitch _ _ a sl _ _ _ _ _ m2 out h1 hn h2, f, k => by
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps h2 f (.Kswitch2 k)
      obtain ⟨S2, A2, B2⟩ : ∃ S2, Smallstep.Star (Cstrategy.Step S ge) S1 E0 S2 ∧
          OutcomeStateMatch e m2 f k out.switch S2 := by
        cases B1 with
        | normal =>
            exact ⟨_, Smallstep.Star.one (ss (.step_skip_break_switch _ _ _ _ _ (.inl rfl))),
              .normal⟩
        | «break» =>
            exact ⟨_, Smallstep.Star.one (ss (.step_skip_break_switch _ _ _ _ _ (.inr rfl))),
              .normal⟩
        | «continue» =>
            exact ⟨_, Smallstep.Star.one (ss (.step_continue_switch _ _ _ _)), .continue⟩
        | return_none k' hk => exact ⟨_, .refl _, .return_none k' hk⟩
        | return_some v ty k' hk => exact ⟨_, .refl _, .return_some v ty k' hk⟩
      exact ⟨S2, star_left0 (ss (.step_switch _ _ _ _ _ _))
        ((eval_expression_to_steps h1 f (.Kswitch1 sl k)).trans
          (star_left0 (ss (.step_expr_switch _ _ _ _ _ _ _ _ hn)) (star_e0 A1 A2))), B2⟩

/-- CompCert's `eval_funcall_to_steps`: a big-step call is a strategy execution from the
    call state to the return state, in any call continuation `k`. -/
theorem eval_funcall_to_steps {m : Mem} {fd : CFundefC} {args : List Val} {t : Trace}
    {m' : Mem} {res : Val} :
    EvalFuncall S ge m fd args t m' res → ∀ (k : Cont), isCallCont k = true →
    Smallstep.Star (Cstrategy.Step S ge) (.Callstate fd args k m) t (.Returnstate res k m')
  | .eval_funcall_internal _ f _ _ _ _ _ _ _ _ _ hnr halloc hbind h hres hfree, k, hk => by
      obtain ⟨S1, A1, B1⟩ := exec_stmt_to_steps h f k
      refine star_left0 (ss (.step_internal_function _ _ _ _ _ _ _ hnr halloc hbind))
        (star_right0 A1 ?_)
      cases B1 with
      | normal =>
          rw [outcomeResultValue_normal hres]
          exact ss (.step_skip_call _ _ _ _ _ hk hfree)
      | «break» => exact absurd hres outcomeResultValue_break
      | «continue» => exact absurd hres outcomeResultValue_continue
      | return_none k' hk' =>
          rw [outcomeResultValue_return_none hres, ← Bigstep.callCont_eq_self hk,
            ← hk']
          exact ss (.step_return_0 _ _ _ _ _ hfree)
      | return_some v ty k' hk' =>
          rw [← Bigstep.callCont_eq_self hk, ← hk']
          exact ss (.step_return_2 _ _ _ _ _ _ _ _ (outcomeResultValue_return_some hres).2
            hfree)
  | .eval_funcall_external _ _ _ _ _ _ _ _ _ hext, k, _ =>
      Smallstep.Star.one (ss (.step_external_function _ _ _ _ _ _ _ _ _ _ hext))

end

/-- CompCert's `bigstep_to_steps`: the conjunction of the five lemmas above. -/
theorem bigstep_to_steps :
    (∀ e m a t m' v, EvalExpression S ge e m a t m' v → ∀ f k,
      Smallstep.Star (Cstrategy.Step S ge) (.ExprState f a k e m) t
        (.ExprState f (.Eval v a.typeof) k e m')) ∧
    (∀ e m K a t m' a', EvalExpr S ge e m K a t m' a' → ∀ C f k, Leftcontext K .RV C →
      Simple a' = true ∧ a'.typeof = a.typeof ∧
        Smallstep.Star (Cstrategy.Step S ge) (.ExprState f (C a) k e m) t
          (.ExprState f (C a') k e m')) ∧
    (∀ e m al t m' al', EvalExprlist S ge e m al t m' al' → ∀ a1 al2 ty C f k,
      Leftcontext .RV .RV C → Simple a1 = true → SimpleList al2 = true →
      SimpleList al' = true ∧
        Smallstep.Star (Cstrategy.Step S ge)
          (.ExprState f (C (.Ecall a1 (ExprlistAppend al2 al) ty)) k e m) t
          (.ExprState f (C (.Ecall a1 (ExprlistAppend al2 al') ty)) k e m')) ∧
    (∀ e m s t m' out, ExecStmt S ge e m s t m' out → ∀ f k,
      ∃ S', Smallstep.Star (Cstrategy.Step S ge) (.State f s k e m) t S' ∧
        OutcomeStateMatch e m' f k out S') ∧
    (∀ m fd args t m' res, EvalFuncall S ge m fd args t m' res → ∀ k, isCallCont k = true →
      Smallstep.Star (Cstrategy.Step S ge) (.Callstate fd args k m) t
        (.Returnstate res k m')) :=
  ⟨fun _ _ _ _ _ _ h => eval_expression_to_steps h,
   fun _ _ _ _ _ _ _ h => eval_expr_to_steps h,
   fun _ _ _ _ _ _ h => eval_exprlist_to_steps h,
   fun _ _ _ _ _ _ h => exec_stmt_to_steps h,
   fun _ _ _ _ _ _ h => eval_funcall_to_steps h⟩

end Bigstep
end CsemDirect
end SafeCompCert
