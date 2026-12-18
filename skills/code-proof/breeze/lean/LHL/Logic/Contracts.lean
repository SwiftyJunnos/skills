-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

/-
  Contract tables with their semantic side (untrusted; nothing is trusted
  beyond `LHL/Core.lean`).  Not imported by the methods' helper modules:
  it is what lets a `Safe` proof stand in for a derivation, and what
  relative completeness is stated with.  The table definitions themselves
  (`Contracts`, `specOf`, `specContracts`) are `LHL/Logic/Tables.lean`.

  * `Safe.no_error`, `Safe.post_of`, `Safe.conseq`.
  * `ExactContracts F`: the exact contracts (a call is allowed where the
    body is safe; its exits are those the body reaches); `exact_holds`
    (an exact contract always holds), `exact_of_safe` (a safe body meets
    the exact contract of its call), `call_facts` (a safe call finds its
    arguments and callee and meets the exact precondition).
  * `specContracts_holds`: an entry of `specContracts` whose contract has
    a `ProcHolds` holds semantically.
  * `specContractsExact`: `specContracts` with the exact contract instead
    of `Contract.unusable` for unlisted procedures.
-/

import LHL.Logic.Tables

namespace LHL

/-! ## Safety -/

/-- A safe command has no faulting run. -/
theorem Safe.no_error {F : ProcTable} {c : Cmd} {σ : State} {Q : Exit → Prop} {k : Fault}
    (h : Safe F c σ Q) (run : BigStep F c σ (.error k)) : False := by
  obtain ⟨_, he, _⟩ := h _ run
  cases he

/-- An exit a safe command reaches satisfies the postcondition. -/
theorem Safe.post_of {F : ProcTable} {c : Cmd} {σ : State} {Q : Exit → Prop} {e : Exit}
    (h : Safe F c σ Q) (run : BigStep F c σ (.ok e)) : Q e := by
  obtain ⟨_, he, hq⟩ := h _ run
  cases he
  exact hq

theorem Safe.conseq {F : ProcTable} {c : Cmd} {σ : State} {Q Q' : Exit → Prop}
    (h : Safe F c σ Q) (hq : ∀ e, Q e → Q' e) : Safe F c σ Q' := by
  intro o run
  obtain ⟨e, rfl, he⟩ := h o run
  exact ⟨e, rfl, hq e he⟩

/-! ## Exact contracts -/

/-- The exact contracts of a procedure table: calling `p` from `i` is
    allowed where the body cannot fault, and the exits are exactly those
    the body reaches. -/
def ExactContracts (F : ProcTable) : Contracts := fun p =>
  { pre := fun i => ∀ proc, F p = some proc →
      Safe F proc.body (calleeEntry i.1 proc i.2) (fun _ => True)
    post := fun i e => ∃ proc, F p = some proc ∧
      BigStep F proc.body (calleeEntry i.1 proc i.2) (.ok e) }

/-- An exact contract always holds: it is discharged semantically for
    free. -/
theorem exact_holds {F : ProcTable} {p : PName} {proc : Proc} {i : InitialState}
    (hp : F p = some proc) (hpre : (ExactContracts F p).pre i) :
    Safe F proc.body (calleeEntry i.1 proc i.2) ((ExactContracts F p).post i) := by
  intro o run
  obtain ⟨e, rfl, -⟩ := hpre proc hp o run
  exact ⟨e, rfl, proc, hp, run⟩

/-- A body safe toward `R` meets the exact contract of its call: the
    exact precondition holds, and every exit it admits satisfies `R`. -/
theorem exact_of_safe {F : ProcTable} {p : PName} {proc : Proc} {i : InitialState}
    {R : Exit → Prop} (hp : F p = some proc)
    (h : Safe F proc.body (calleeEntry i.1 proc i.2) R) :
    (ExactContracts F p).pre i ∧ ∀ e, (ExactContracts F p).post i e → R e := by
  refine ⟨fun proc' hp' => ?_, fun e ⟨proc', hp', run⟩ => ?_⟩
  · rw [hp] at hp'; cases hp'
    exact h.conseq fun _ _ => trivial
  · rw [hp] at hp'; cases hp'
    exact h.post_of run

/-- The arguments of a safe call evaluate, its callee exists, and the
    exact precondition holds.  `c` is the call command (`call` or
    `lcall`); the hypotheses are its three faulting big-step rules. -/
theorem call_facts {F : ProcTable} {σ : State} {p : PName} {args : List Expr}
    {c : Cmd} {Q : Exit → Prop} (h : Safe F c σ Q)
    (herr : ∀ k, evalArgs args σ = .error k → BigStep F c σ (.error k))
    (hundef : ∀ vs, evalArgs args σ = .ok vs → F p = none →
      BigStep F c σ (.error .undefinedProcedure))
    (hbody : ∀ vs proc k, evalArgs args σ = .ok vs → F p = some proc →
      BigStep F proc.body (calleeEntry σ.glob proc vs) (.error k) →
      BigStep F c σ (.error k)) :
    ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      (ExactContracts F p).pre (σ.glob, vs) := by
  cases ha : evalArgs args σ with
  | error k => exact (h.no_error (herr k ha)).elim
  | ok vs =>
      cases hp : F p with
      | none => exact (h.no_error (hundef vs ha hp)).elim
      | some proc =>
          refine ⟨vs, proc, rfl, rfl, fun proc' hp' o run => ?_⟩
          rw [hp] at hp'; cases hp'
          cases o with
          | error k => exact (h.no_error (hbody vs proc k ha hp run)).elim
          | ok e => exact ⟨e, rfl, trivial⟩

/-- An entry of `specContracts` holds semantically when its listed
    contract is known to hold (`ProcHolds`); an unlisted entry admits no
    call. -/
theorem specContracts_holds {F : ProcTable} {specs : List (PName × Contract)} {p : PName}
    {proc : Proc} {i : InitialState} (hp : F p = some proc)
    (hpre : (specContracts F specs p).pre i)
    (hlisted : ∀ s, specOf specs p = some s → ProcHolds s F p) :
    Safe F proc.body (calleeEntry i.1 proc i.2) ((specContracts F specs p).post i) := by
  cases hs : specOf specs p with
  | none =>
      rw [specContracts_none hs] at hpre
      exact hpre.elim
  | some s =>
      rw [specContracts_of hs] at hpre ⊢
      obtain ⟨proc', hp', H⟩ := hlisted s hs
      rw [hp] at hp'; cases hp'
      exact H i (hpre.1 proc hp) hpre.2


/-- `specContracts` with an exact fallback: an unlisted procedure keeps
    its exact contract, which always holds, so calling it needs only the
    safety of its body. -/
def specContractsExact (F : ProcTable) (specs : List (PName × Contract)) : Contracts :=
  fun p =>
    match specOf specs p with
    | some s => s.withArity F p
    | none => ExactContracts F p

theorem specContractsExact_of {F : ProcTable} {specs : List (PName × Contract)} {p : PName}
    {s : Contract} (hs : specOf specs p = some s) :
    specContractsExact F specs p = s.withArity F p := by
  simp [specContractsExact, hs]

theorem specContractsExact_none {F : ProcTable} {specs : List (PName × Contract)} {p : PName}
    (hs : specOf specs p = none) : specContractsExact F specs p = ExactContracts F p := by
  simp [specContractsExact, hs]

end LHL
