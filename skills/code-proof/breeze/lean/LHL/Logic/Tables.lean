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
  Procedure contract tables, shared by the program logics (untrusted;
  nothing is trusted beyond `LHL/Core.lean`).

  * `Contracts`: one `Contract` (Core's contract shape) per procedure
    name.  A logic calls `p` from the initial state `i = (γ, vs)` (the
    caller's globals, the argument values) under `(Γ p).pre i` and
    assumes `(Γ p).post i` of the exit.
  * `specOf`, `specContracts`: the table of a list of `(name, Contract)`
    pairs.  A listed procedure must be called with the declared number of
    arguments and its precondition; an unlisted one gets
    `Contract.unusable` (precondition `False`): it cannot be called.
  * `Contract.framed vars arrs c`: `c` with a frame in its postcondition:
    every global scalar outside `vars` and every array outside `arrs` ends
    as the call found it.

  Imports `LHL.Lib.Eval` (and through it `LHL.Lib.Data`), so that the
  shared library is in the closure of whatever builds on the tables.

  Nothing here mentions `Safe` or `BigStep`.  The semantic side (exact
  contracts, the table with an exact fallback, the facts relating tables
  to `Safe`) is `LHL/Logic/Contracts.lean`, not in a task's scope.
-/

import LHL.Lib.Eval

namespace LHL

/-- A contract table: one `Contract` per procedure name. -/
abbrev Contracts := PName → Contract

/-! ## Tables from lists of `Contract`s -/

/-- The first contract given for `p` in a list. -/
def specOf : List (PName × Contract) → PName → Option Contract
  | [], _ => none
  | (p', s) :: t, p => if p' = p then some s else specOf t p

theorem specOf_append (l₁ l₂ : List (PName × Contract)) (p : PName) :
    specOf (l₁ ++ l₂) p = match specOf l₁ p with
      | some s => some s
      | none => specOf l₂ p := by
  induction l₁ with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨p', s⟩ := hd
      simp only [List.cons_append, specOf]
      split <;> simp_all

/-- The contract no call can use: its precondition is `False`. -/
def Contract.unusable : Contract := ⟨fun _ => False, fun _ _ => False⟩

/-- `s` with the arity check in its precondition: a call must pass as
    many arguments as the callee declares parameters. -/
def Contract.withArity (F : ProcTable) (p : PName) (s : Contract) : Contract where
  pre := fun i => (∀ proc, F p = some proc → i.2.length = proc.params.length) ∧ s.pre i
  post := s.post

/-- The contract table of a list of procedure contracts.  A listed
    procedure gets its contract with the arity check; an unlisted one
    cannot be called (`Contract.unusable`). -/
def specContracts (F : ProcTable) (specs : List (PName × Contract)) : Contracts := fun p =>
  match specOf specs p with
  | some s => s.withArity F p
  | none => Contract.unusable

theorem specContracts_of {F : ProcTable} {specs : List (PName × Contract)} {p : PName}
    {s : Contract} (hs : specOf specs p = some s) :
    specContracts F specs p = s.withArity F p := by
  simp [specContracts, hs]

theorem specContracts_none {F : ProcTable} {specs : List (PName × Contract)} {p : PName}
    (hs : specOf specs p = none) : specContracts F specs p = Contract.unusable := by
  simp [specContracts, hs]

/-- The precondition of a listed contract, from the arity and `s.pre`. -/
theorem specContracts_pre {F : ProcTable} {specs : List (PName × Contract)} {p : PName}
    {s : Contract} {proc : Proc} {i : InitialState}
    (hs : specOf specs p = some s) (hp : F p = some proc)
    (hlen : i.2.length = proc.params.length) (hpre : s.pre i) :
    (specContracts F specs p).pre i := by
  rw [specContracts_of hs]
  exact ⟨fun proc' hp' => by rw [hp] at hp'; cases hp'; exact hlen, hpre⟩

theorem specContracts_post {F : ProcTable} {specs : List (PName × Contract)} {p : PName}
    {s : Contract} (hs : specOf specs p = some s) :
    (specContracts F specs p).post = s.post := by
  rw [specContracts_of hs]; rfl

/-! ## Frames -/

/-- `c` with a frame: the postcondition also says that every global scalar
    not in `vars` and every array not in `arrs` is unchanged, relative to
    the globals of the call's initial state `i.1`.  The precondition is
    `c`'s. -/
def Contract.framed (vars : List GVar) (arrs : List GAVar) (c : Contract) : Contract where
  pre := c.pre
  post := fun i e =>
    c.post i e ∧
      (∀ g, g ∉ vars → e.state.glob.vars g = i.1.vars g) ∧
      (∀ a, a ∉ arrs → e.state.glob.arrs a = i.1.arrs a)

theorem Contract.framed_pre (vars : List GVar) (arrs : List GAVar) (c : Contract) :
    (c.framed vars arrs).pre = c.pre := rfl

theorem Contract.framed_post {vars : List GVar} {arrs : List GAVar} {c : Contract}
    {i : InitialState} {e : Exit} :
    (c.framed vars arrs).post i e ↔
      c.post i e ∧
        (∀ g, g ∉ vars → e.state.glob.vars g = i.1.vars g) ∧
        (∀ a, a ∉ arrs → e.state.glob.arrs a = i.1.arrs a) := Iff.rfl

/-- The framed postcondition implies the original one. -/
theorem Contract.post_of_framed {vars : List GVar} {arrs : List GAVar} {c : Contract}
    {i : InitialState} {e : Exit} (h : (c.framed vars arrs).post i e) : c.post i e := h.1

/-- A global scalar outside the frame is unchanged. -/
theorem Contract.framed_var {vars : List GVar} {arrs : List GAVar} {c : Contract}
    {i : InitialState} {e : Exit} (h : (c.framed vars arrs).post i e) {g : GVar}
    (hg : g ∉ vars) : e.state.glob.vars g = i.1.vars g := h.2.1 g hg

/-- An array outside the frame is unchanged. -/
theorem Contract.framed_arr {vars : List GVar} {arrs : List GAVar} {c : Contract}
    {i : InitialState} {e : Exit} (h : (c.framed vars arrs).post i e) {a : GAVar}
    (ha : a ∉ arrs) : e.state.glob.arrs a = i.1.arrs a := h.2.2 a ha

/-- Building a framed postcondition. -/
theorem Contract.framed_post_of {vars : List GVar} {arrs : List GAVar} {c : Contract}
    {i : InitialState} {e : Exit} (hpost : c.post i e)
    (hv : ∀ g, g ∉ vars → e.state.glob.vars g = i.1.vars g)
    (ha : ∀ a, a ∉ arrs → e.state.glob.arrs a = i.1.arrs a) :
    (c.framed vars arrs).post i e := ⟨hpost, hv, ha⟩

/-- A larger frame is a weaker postcondition. -/
theorem Contract.framed_mono {vars vars' : List GVar} {arrs arrs' : List GAVar} {c : Contract}
    (hv : ∀ g ∈ vars, g ∈ vars') (ha : ∀ a ∈ arrs, a ∈ arrs') {i : InitialState} {e : Exit}
    (h : (c.framed vars arrs).post i e) : (c.framed vars' arrs').post i e :=
  ⟨h.1, fun g hg => h.2.1 g (fun hm => hg (hv g hm)),
    fun a ha' => h.2.2 a (fun hm => ha' (ha a hm))⟩

end LHL
