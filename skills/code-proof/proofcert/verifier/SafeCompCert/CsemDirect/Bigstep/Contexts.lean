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
import SafeCompCert.CsemDirect.Bigstep.Defs

/-!
# Big-step to small-step: contexts, outcomes and trace helpers

Port of the helper lemmas of section `BIGSTEP` of CompCert 3.17 `cfrontend/Cstrategy.v`
(LGPL), Coq lines 2120–2172, used by `bigstep_to_steps` (`Bigstep/ToSteps.lean`):

| Coq | Lean |
|---|---|
| `outcome_state_match e m f k out S` | `OutcomeStateMatch e m f k out S` |
| `is_call_cont_call_cont` | `callCont_eq_self` (`Bigstep/ContIndep.lean`) |
| `leftcontext_compose`, `leftcontextlist_compose` | `leftcontext_compose`, `leftcontextlist_compose` |
| `exprlist_app_leftcontext` | `exprlist_app_leftcontext` |
| `exprlist_app_simple` | `exprlist_app_simple` |
| `exprlist_app` (Coq line 907), `simple`, `simplelist`, `leftcontext` | the port's `Cstrategy.ExprlistAppend`, `Cstrategy.Simple`, `Cstrategy.SimpleList`, `Cstrategy.Leftcontext` |

Lean-only helpers: the elimination lemmas of `OutcomeResultValue` (Coq uses `destruct` on
the return type inline) and the trace-normalising forms of `Smallstep.Star` (Coq uses
`traceEq`).
-/

namespace SafeCompCert
namespace CsemDirect
namespace Bigstep

open CompCert
open CompCert.Cstrategy

/-! ## Outcomes and states -/

/-- CompCert's `outcome_state_match e m f k out S`: the small-step state `S` reached at the
    end of the execution of a statement of function `f` in continuation `k` corresponds to
    the outcome `out`. -/
inductive OutcomeStateMatch (e : CEnv) (m : Mem) (f : Function) (k : Cont) :
    Outcome → CState → Prop where
  | normal : OutcomeStateMatch e m f k .normal (.State f .Sskip k e m)
  | break : OutcomeStateMatch e m f k .break (.State f .Sbreak k e m)
  | continue : OutcomeStateMatch e m f k .continue (.State f .Scontinue k e m)
  | return_none (k' : Cont) :
      callCont k' = callCont k →
      OutcomeStateMatch e m f k (.return none) (.State f (.Sreturn none) k' e m)
  | return_some (v : Val) (ty : CType) (k' : Cont) :
      callCont k' = callCont k →
      OutcomeStateMatch e m f k (.return (some (v, ty)))
        (.ExprState f (.Eval v ty) (.Kreturn k') e m)

theorem outcomeResultValue_normal {t : CType} {v : Val} {m : Mem}
    (h : OutcomeResultValue .normal t v m) : v = .Vundef := by
  cases t <;> simp_all [OutcomeResultValue]

theorem outcomeResultValue_return_none {t : CType} {v : Val} {m : Mem}
    (h : OutcomeResultValue (.return none) t v m) : v = .Vundef := by
  cases t <;> simp_all [OutcomeResultValue]

theorem outcomeResultValue_return_some {t ty : CType} {v v' : Val} {m : Mem}
    (h : OutcomeResultValue (.return (some (v', ty))) t v m) :
    t ≠ .Tvoid ∧ semCast v' ty t m = some v := by
  simpa [OutcomeResultValue] using h

theorem outcomeResultValue_break {t : CType} {v : Val} {m : Mem} :
    ¬ OutcomeResultValue .break t v m := by
  simp [OutcomeResultValue]

theorem outcomeResultValue_continue {t : CType} {v : Val} {m : Mem} :
    ¬ OutcomeResultValue .continue t v m := by
  simp [OutcomeResultValue]

/-! ## Left contexts -/

/-- CompCert's `leftcontext_compose`. -/
theorem leftcontext_compose {k2 k3 : Kind} {C2 : Expr → Expr}
    (h2 : Leftcontext k2 k3 C2) : ∀ {k1 : Kind} {C1 : Expr → Expr},
    Leftcontext k1 k2 C1 → Leftcontext k1 k3 (fun x => C2 (C1 x)) := by
  induction h2 using Leftcontext.rec
    (motive_2 := fun C2 _ => ∀ {k1 : Kind} {C1 : Expr → Expr},
      Leftcontext k1 k2 C1 → Leftcontextlist k1 (fun x => C2 (C1 x))) with
  | lctx_top => intro _ _ h1; exact h1
  | lctx_binop_right _ _ _ _ hs _ ih =>
      intro _ _ h1; exact .lctx_binop_right _ _ _ _ _ hs (ih h1)
  | lctx_assign_right _ _ _ hs _ ih =>
      intro _ _ h1; exact .lctx_assign_right _ _ _ _ hs (ih h1)
  | lctx_assignop_right _ _ _ _ _ hs _ ih =>
      intro _ _ h1; exact .lctx_assignop_right _ _ _ _ _ _ hs (ih h1)
  | lctx_call_right _ _ _ hs _ ih =>
      intro _ _ h1; exact .lctx_call_right _ _ _ _ hs (ih h1)
  | lctx_list_head _ _ _ ih => exact .lctx_list_head _ _ _ (ih (by assumption))
  | lctx_list_tail _ _ hs _ ih => exact .lctx_list_tail _ _ _ hs (ih (by assumption))
  | _ => rename_i ih; intro _ _ h1; constructor; exact ih h1

/-- CompCert's `leftcontextlist_compose`. -/
theorem leftcontextlist_compose {k2 : Kind} {C2 : Expr → Exprlist} :
    Leftcontextlist k2 C2 → ∀ {k1 : Kind} {C1 : Expr → Expr},
    Leftcontext k1 k2 C1 → Leftcontextlist k1 (fun x => C2 (C1 x))
  | .lctx_list_head _ _ el h, _, _, h1 => .lctx_list_head _ _ el (leftcontext_compose h h1)
  | .lctx_list_tail _ _ e1 hs h, _, _, h1 =>
      .lctx_list_tail _ _ e1 hs (leftcontextlist_compose h h1)

/-- CompCert's `exprlist_app_leftcontext`. -/
theorem exprlist_app_leftcontext (rl1 rl2 : Exprlist) (h : SimpleList rl1 = true) :
    Leftcontextlist .RV (fun x => ExprlistAppend rl1 (.Econs x rl2)) := by
  cases rl1 with
  | Enil => exact .lctx_list_head .RV (fun x => x) rl2 (.lctx_top .RV)
  | Econs r rl =>
      simp only [SimpleList, Bool.and_eq_true] at h
      exact .lctx_list_tail .RV _ r h.1 (exprlist_app_leftcontext rl rl2 h.2)
termination_by rl1

/-- CompCert's `exprlist_app_simple`. -/
theorem exprlist_app_simple (rl1 rl2 : Exprlist) :
    SimpleList (ExprlistAppend rl1 rl2) = (SimpleList rl1 && SimpleList rl2) := by
  cases rl1 with
  | Enil => simp [ExprlistAppend, SimpleList]
  | Econs r rl =>
      simp [ExprlistAppend, SimpleList, exprlist_app_simple rl rl2, Bool.and_assoc]
termination_by rl1

/-! ## Trace-normalising forms of `Star` -/

section Star

variable {State : Type} {step : State → Trace → State → Prop}

/-- `Star` with its trace rewritten by an equation (Coq's `traceEq` side goals). -/
theorem star_trace {s1 s2 : State} {t t' : Trace} (h : Smallstep.Star step s1 t s2)
    (ht : t = t') : Smallstep.Star step s1 t' s2 := ht ▸ h

/-- A silent step followed by a sequence. -/
theorem star_left0 {s1 s2 s3 : State} {t : Trace} (h1 : step s1 E0 s2)
    (h2 : Smallstep.Star step s2 t s3) : Smallstep.Star step s1 t s3 :=
  star_trace (Smallstep.Star.left h1 h2) (by simp [E0])

/-- A sequence followed by a silent step. -/
theorem star_right0 {s1 s2 s3 : State} {t : Trace} (h1 : Smallstep.Star step s1 t s2)
    (h2 : step s2 E0 s3) : Smallstep.Star step s1 t s3 :=
  star_trace (Smallstep.Star.right h1 h2) (by simp [E0])

/-- A sequence followed by a silent sequence. -/
theorem star_e0 {s1 s2 s3 : State} {t : Trace} (h1 : Smallstep.Star step s1 t s2)
    (h2 : Smallstep.Star step s2 E0 s3) : Smallstep.Star step s1 t s3 :=
  star_trace (h1.trans h2) (by simp [E0])

end Star

end Bigstep
end CsemDirect
end SafeCompCert
