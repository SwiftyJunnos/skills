/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.CsemRel

/-!
# Pure Csem transitions

The *pure* transitions of Csem are the expression transitions that neither
touch the environment nor leave the expression: an l-value head reduction, a
silent r-value head reduction other than a builtin, or the transition to
`Stuckstate`.  Under `VerifierWF` two distinct Csem transitions from the same
state are either both pure or both the same effectful head redex resolved by
the environment (`CsemConfluence`).

"Pure" does not mean "memory-free": a pure transition may read and write
(non-volatile) memory (`red_rvalof`, `red_assign`, `red_postincr`, ...); it
only emits no event and stays inside the current expression.  That two pure
transitions can be reordered is not a property of `PStep` alone: it comes
from the R2 unordered-operand discipline of `VerifierWF`
(`CsemConfluence`, `CsemConfluenceR2`).

`weight` extends `PureMeasure.pureFuel` with enough weight on compound
assignments and increments so that every pure transition decreases the
rank of the state, including the expanding `red_assignop`/`red_postincr`.
-/

namespace SafeCompCert
namespace CsemPureStep

open CompCert

/-- Builtin head redexes, which are resolved by the environment. -/
def IsBuiltin : Expr → Prop
  | .Ebuiltin .. => True
  | _ => False

/-- A pure head reduction of the given kind. -/
inductive Red (S : ExtSpec) (ge : CGenv) (env : CEnv) (m : Mem) :
    Kind → Expr → Expr → Mem → Prop where
  | lred {a a' : Expr} {m' : Mem} :
      Lred ge env a m a' m' → Red S ge env m .LV a a' m'
  | rred {a a' : Expr} {m' : Mem} :
      Rred S ge a m E0 a' m' → ¬ IsBuiltin a → Red S ge env m .RV a a' m'

/-- Pure Csem transitions. -/
inductive PStep (S : ExtSpec) (ge : CGenv) : CState → CState → Prop where
  | red (C : Expr → Expr) (f : Function) (a : Expr) (k : Cont) (env : CEnv)
      (m : Mem) (a' : Expr) (m' : Mem) (K : Kind) :
      Context K .RV C → Red S ge env m K a a' m' →
      PStep S ge (.ExprState f (C a) k env m) (.ExprState f (C a') k env m')
  | stuck (C : Expr → Expr) (f : Function) (a : Expr) (k : Cont) (env : CEnv)
      (m : Mem) (K : Kind) :
      Context K .RV C → ¬ ImmSafe S ge env K a m →
      PStep S ge (.ExprState f (C a) k env m) .Stuckstate

theorem pstep_step {S : ExtSpec} {ge : CGenv} {s s' : CState}
    (h : PStep S ge s s') : Step S ge s E0 s' := by
  cases h with
  | red C f a k env m a' m' K hC hred =>
      cases hred with
      | lred h => exact Or.inl (.step_lred _ _ _ _ _ _ _ _ h hC)
      | rred h _ => exact Or.inl (.step_rred _ _ _ _ _ _ _ _ _ h hC)
  | stuck C f a k env m K hC hns =>
      exact Or.inl (.step_stuck _ _ _ _ _ _ _ hC hns)

/-! ## Rank -/

mutual

def weight : Expr → Nat
  | .Eval _ _ | .Eloc _ _ _ _ => 0
  | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ => 1
  | .Efield e _ _ | .Evalof e _ | .Ederef e _ | .Eaddrof e _
  | .Eunop _ e _ | .Ecast e _ | .Eparen e _ _ =>
      weight e + 1
  | .Epostincr _ e _ => weight e + 4
  | .Ebinop _ e₁ e₂ _ | .Eassign e₁ e₂ _ | .Ecomma e₁ e₂ _ =>
      weight e₁ + weight e₂ + 1
  | .Eseqand e₁ e₂ _ | .Eseqor e₁ e₂ _ =>
      weight e₁ + weight e₂ + 2
  | .Eassignop _ e₁ e₂ _ _ => weight e₁ + weight e₂ + 3
  | .Econdition e₁ e₂ e₃ _ =>
      weight e₁ + weight e₂ + weight e₃ + 2
  | .Ecall callee args _ => weight callee + weightList args + 1
  | .Ebuiltin _ _ args _ => weightList args + 1

def weightList : Exprlist → Nat
  | .Enil => 0
  | .Econs e es => weight e + weightList es

end

theorem red_weight_lt {S : ExtSpec} {ge : CGenv} {env : CEnv} {m m' : Mem}
    {K : Kind} {a a' : Expr} (h : Red S ge env m K a a' m') :
    weight a' < weight a := by
  cases h with
  | lred h => cases h <;> simp [weight]
  | rred h hb =>
      cases h <;> simp_all [IsBuiltin, weight] <;> (try split) <;> omega

theorem context_weight_lt
    {fromKind toKind : Kind} {C : Expr → Expr} (hC : Context fromKind toKind C)
    {before after : Expr} (hlt : weight after < weight before) :
    weight (C after) < weight (C before) := by
  induction hC using Context.rec
    (motive_2 := fun (C : Expr → Exprlist) (_ : Contextlist fromKind C) =>
      ∀ {before after : Expr}, weight after < weight before →
        weightList (C after) < weightList (C before))
    generalizing before after <;>
    simp_all [weight, weightList] <;> omega

/-- Rank of a Csem state: expression states count their remaining weight. -/
def rank : CState → Nat
  | .ExprState _ e _ _ _ => weight e + 1
  | _ => 0

theorem pstep_rank {S : ExtSpec} {ge : CGenv} {s s' : CState}
    (h : PStep S ge s s') : rank s' < rank s := by
  cases h with
  | red C f a k env m a' m' K hC hred =>
      have := context_weight_lt hC (red_weight_lt hred)
      simp only [rank]; omega
  | stuck => simp [rank]

end CsemPureStep
end SafeCompCert
