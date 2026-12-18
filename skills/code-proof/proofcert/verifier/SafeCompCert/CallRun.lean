/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Common.Smallstep

/-!
# Runs up to the first stopping state

`RunUntil step stop s t s'`: a run of `step` from `s` to `s'` with trace `t`
in which `s'` is the **first** state satisfying `stop` (no earlier state,
`s` included, satisfies it).  Instantiated with `stop := (· is a return
state to the caller continuation k)`, a run from a call state is exactly the
run of that call up to its own return: a later return to the same `k` (a
loop calling the same function from the same point) is excluded.

This is the shared notion of "run of a call" used to state function
specifications on small-step semantics (partial correctness: every such run
satisfies the postcondition) and their preservation by the passes.
-/

namespace SafeCompCert
namespace CallRun

open CompCert
open CompCert.Smallstep

universe u

/-- `RunUntil step stop s t s'`: `s'` is the first state of the run from `s`
satisfying `stop`. -/
inductive RunUntil {State : Type u} (step : State → Trace → State → Prop)
    (stop : State → Prop) : State → Trace → State → Prop where
  | done (s : State) : stop s → RunUntil step stop s [] s
  | step {s s₁ s₂ : State} {t₁ t₂ : Trace} :
      ¬ stop s → step s t₁ s₁ → RunUntil step stop s₁ t₂ s₂ →
      RunUntil step stop s (t₁ ++ t₂) s₂

variable {State : Type u} {step : State → Trace → State → Prop} {stop : State → Prop}

theorem RunUntil.stop_end {s t s'} (h : RunUntil step stop s t s') : stop s' := by
  induction h with
  | done _ h => exact h
  | step _ _ _ ih => exact ih

theorem RunUntil.star {s t s'} (h : RunUntil step stop s t s') : Star step s t s' := by
  induction h with
  | done _ _ => exact .refl _
  | step _ hs _ ih => exact .step hs ih

/-- If stop states have no successor (e.g. return states to `Kstop`, which
is a call continuation), a `Star` run ending in a stop state is a first-stop
run. -/
theorem RunUntil.of_star_terminal (hterm : ∀ s, stop s → ∀ t s', ¬ step s t s')
    {s s' : State} {t : Trace} (h : Star step s t s') (hs : stop s') :
    RunUntil step stop s t s' := by
  induction h with
  | refl => exact .done _ hs
  | step h₁ _ ih => exact .step (fun hst => hterm _ hst _ _ h₁) h₁ (ih hs)

/-- With terminal stop states, `RunUntil` to a stop state is plain `Star`. -/
theorem RunUntil.iff_star_of_terminal (hterm : ∀ s, stop s → ∀ t s', ¬ step s t s')
    {s s' : State} {t : Trace} (hs : stop s') :
    RunUntil step stop s t s' ↔ Star step s t s' :=
  ⟨RunUntil.star, fun h => RunUntil.of_star_terminal hterm h hs⟩

end CallRun
end SafeCompCert
