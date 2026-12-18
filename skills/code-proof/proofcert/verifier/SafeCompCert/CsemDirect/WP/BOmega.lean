/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import Lean.Elab.Tactic.Simp
import SafeCompCert.CsemDirect.LocalStore.Clean

/-!
# `bomega`: the fast path

`bomega` (`LocalStore/Clean.lean`) is `omega` through the reducible abbreviations `Block := Positive := Nat`, which
`omega` does not see through (it matches `Nat`/`Int` syntactically): its script `(try simp only [Block, Positive] at
*); omega` rewrites every hypothesis of the local context at every call, a cost proportional to the size of the
context (in the WP proofs, about 0.2 ms per local declaration, 70 % of the time of a `bomega`).

`bomega_fast` (tried first by `bomega`; track compile-perf/wptac2, after `Ossl/Tac.lean`'s `bomega_dsimp` of track
compile-perf/ossl) unfolds the two abbreviations with `dsimp` only in the target and in the hypotheses `omega` itself
reads: it inspects each hypothesis type up to `whnfR`, as `omega` does (comparisons and divisibility over
`Nat`/`Int`/`Fin`, here also `Block`/`Positive`; `¬`, `∧`, `∨`, `↔`, `∃`, subtypes, lexicographic pairs, `False`,
propositional implications), then runs `omega`.  Performance only: when it fails, `bomega` runs its original script
from the same state, so the set of goals `bomega` closes is unchanged (a superset), and every proof is checked by the
kernel as before.
-/

namespace SafeCompCert
namespace CsemDirect
namespace WP

open Lean Meta Elab Tactic

/-- The arithmetic types `omega` reads, and the abbreviations of `Nat` it does not see through. -/
private def bomegaArith (α : Lean.Expr) : Bool :=
  α.isConstOf ``Nat || α.isConstOf ``Int || α.isConstOf ``CompCert.Block ||
    α.isConstOf ``CompCert.Positive || α.isAppOfArity ``Fin 1

/-- A hypothesis type (in weak head normal form for reducible constants) of a shape `omega` reads. -/
private def bomegaShaped (t : Lean.Expr) : Bool :=
  if t.isArrow then true else
  match t.getAppFn with
  | .const n _ =>
    if n == ``Eq || n == ``Ne || n == ``LE.le || n == ``LT.lt || n == ``GT.gt || n == ``GE.ge ||
        n == ``Dvd.dvd then
      bomegaArith (t.getArg! 0)
    else
      n == ``Not || n == ``And || n == ``Or || n == ``Iff || n == ``Exists || n == ``Subtype ||
        n == ``Prod.Lex || n == ``False
  | _ => false

/-- `omega` after `dsimp only [CompCert.Block, CompCert.Positive]` in the target and in the hypotheses of a
shape `omega` reads (`bomegaShaped`). -/
@[tactic SafeCompCert.CsemDirect.LocalStore.bomegaFast] def evalBomegaFast : Tactic := fun _ => do
  let { ctx, simprocs, .. } ← mkSimpContext
    (← `(tactic| dsimp -failIfUnchanged only [CompCert.Block, CompCert.Positive])) (eraseLocal := false)
    (kind := .dsimp)
  let g ← getMainGoal
  let g? ← g.withContext do
    let mut fvs : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if bomegaShaped (← whnfR t).consumeMData then
        if ← isProp t then fvs := fvs.push d.fvarId
    return (← dsimpGoal g ctx simprocs (fvarIdsToSimp := fvs)).1
  match g? with
  | none => replaceMainGoal []
  | some g' =>
    replaceMainGoal [g']
    evalTactic (← `(tactic| omega))

end WP
end CsemDirect
end SafeCompCert
