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
  The weakest-precondition method (untrusted; nothing is trusted beyond
  `LHL.Core`): the judgment, its rules, and the task statement.

  `WpD F Γ c Q σ`: from the one state `σ`, `c` cannot fault and every
  exit it reaches (fall-through or return) satisfies `Q`, with `F` the
  procedure table and `Γ` a contract table.

  The rules are the big-step rules read backwards, one per command and
  per outcome a safe run can take.  A leaf premise names the value an
  expression evaluates to in `σ` (`evalExpr e σ = .ok v`), so a
  derivation is a symbolic execution whose case splits happen in Lean;
  its only abstraction points are the intermediate assertion of `seq`,
  the loop invariant, and the contracts of called procedures.  A command
  that faults has no rule.  There is no consequence constructor:
  consequence is admissible (`WpD.conseq`, `LHL/WP/WPHelpers.lean`), so
  every inversion is a `cases`.

  Calls are by contract (`Contracts`, `LHL/Logic/Tables.lean`, shared
  with the other logics): `Γ p` is a `Contract` (precondition on the
  caller's globals and the argument values, postcondition on the
  callee's exit), and `Valid F Γ` asks every body to derive its contract
  assuming all of them (recursion).  The rules also ask for
  `F p = some proc` (a call of an undefined name faults) and, for
  `x := p(args)`, a returned value (a value-less exit faults
  `noReturnValue`).  No arity check: the semantics runs a call with any
  number of arguments, and so do the rules.

  The task statement of the method is `ProgramProvable spec program`
  (end of the file): some contract table is valid and derives `main`'s
  body from every admitted entry state.

  | Section | Content |
  |---|---|
  | The judgment | `onOk`, `WpD` |
  | Contract tables and programs | `Valid`, `ProgramWp`, `ProcWp` |
  | The task statement | `ProgramProvable` |
  | (header) | `wp_simp_set`, the method's simp set (filled by the helpers) |

  Helpers (derived rules, evaluation lemmas, tactics):
  `LHL/WP/WPHelpers.lean`.  Soundness, completeness and
  `programProvable_iff_holds`: `LHL/WP/WPSoundAndComplete.lean`.
-/

import LHL.Logic.Tables
import Lean.Meta.Tactic.Simp.RegisterCommand

/-- The method's simp set, filled by `LHL/WP/WPHelpers.lean` (used by its
    tactic `wp_simp`; none of its lemmas is a global `simp` lemma). -/
register_simp_attr wp_simp_set

/-- The per-command `↔` lemmas of `LHL/WP/WPHelpers.lean` (`WpD.*_iff`):
    `simp only [wp_calc, wp_simp_set]` turns loop-free code into one
    verification condition. -/
register_simp_attr wp_calc

namespace LHL.WP

/-! ## The judgment -/

/-- What `c₁` owes in `c₁ ;; c₂`, and a loop body owes: `M` on
    fall-through, `Q` itself on a return. -/
def onOk (M : Assn) (Q : Exit → Prop) : Exit → Prop
  | .ok σ => M σ
  | .ret mv σ => Q (.ret mv σ)

/-- `WpD F Γ c Q σ`: from `σ`, `c` cannot fault and every exit satisfies
    `Q`; calls are justified by the contracts `Γ`. -/
inductive WpD (F : ProcTable) (Γ : Contracts) : Cmd → (Exit → Prop) → State → Prop where
  | skip {Q σ} :
      Q (.ok σ) →
      WpD F Γ .skip Q σ
  | lassign {Q σ x e v} :
      evalExpr e σ = .ok v →
      Q (.ok (σ.updLocal x v)) →
      WpD F Γ (.lassign x e) Q σ
  | gassign {Q σ gx e v} :
      evalExpr e σ = .ok v →
      Q (.ok (σ.updGVar gx v)) →
      WpD F Γ (.gassign gx e) Q σ
  | store {Q σ ga idx val i v} :
      evalExpr idx σ = .ok i →
      evalExpr val σ = .ok v →
      0 ≤ i → i.toNat < (σ.glob.arrs ga).length →
      Q (.ok (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))) →
      WpD F Γ (.store ga idx val) Q σ
  | havocL {Q σ x} :
      (∀ v, Q (.ok (σ.updLocal x v))) →
      WpD F Γ (.havocL x) Q σ
  | havocG {Q σ gx} :
      (∀ v, Q (.ok (σ.updGVar gx v))) →
      WpD F Γ (.havocG gx) Q σ
  | assert {Q σ b} :
      evalBExpr b σ = .ok true →
      Q (.ok σ) →
      WpD F Γ (.assert b) Q σ
  | assume_true {Q σ b} :
      evalBExpr b σ = .ok true →
      Q (.ok σ) →
      WpD F Γ (.assume b) Q σ
  /-- A false `assume` reaches no exit, so it owes nothing. -/
  | assume_false {Q σ b} :
      evalBExpr b σ = .ok false →
      WpD F Γ (.assume b) Q σ
  | ret {Q σ} :
      Q (.ret none σ) →
      WpD F Γ .ret Q σ
  | retv {Q σ e v} :
      evalExpr e σ = .ok v →
      Q (.ret (some v) σ) →
      WpD F Γ (.retv e) Q σ
  /-- `M` holds wherever `c₁` falls through; a return of `c₁` owes `Q`. -/
  | seq {Q σ c₁ c₂} (M : Assn) :
      WpD F Γ c₁ (onOk M Q) σ →
      (∀ τ, M τ → WpD F Γ c₂ Q τ) →
      WpD F Γ (.seq c₁ c₂) Q σ
  | ite_true {Q σ b c₁ c₂} :
      evalBExpr b σ = .ok true →
      WpD F Γ c₁ Q σ →
      WpD F Γ (.ite b c₁ c₂) Q σ
  | ite_false {Q σ b c₁ c₂} :
      evalBExpr b σ = .ok false →
      WpD F Γ c₂ Q σ →
      WpD F Γ (.ite b c₁ c₂) Q σ
  /-- The invariant `I` holds now, the guard evaluates under it, the body
      restores it (a return of the body owes `Q`), and it gives `Q` when
      the guard is false.  Partial correctness: no variant. -/
  | whileDo {Q σ b c} (I : Assn) :
      I σ →
      (∀ τ, I τ → ∃ bv, evalBExpr b τ = .ok bv) →
      (∀ τ, I τ → evalBExpr b τ = .ok true → WpD F Γ c (onOk I Q) τ) →
      (∀ τ, I τ → evalBExpr b τ = .ok false → Q (.ok τ)) →
      WpD F Γ (.whileDo b c) Q σ
  /-- A call by contract: the callee exists, its precondition holds on
      the caller's globals and the argument values, and every exit its
      postcondition admits gives `Q` once the caller's locals are back. -/
  | call {Q σ p args vs proc} :
      evalArgs args σ = .ok vs →
      F p = some proc →
      (Γ p).pre (σ.glob, vs) →
      (∀ e, (Γ p).post (σ.glob, vs) e → Q (.ok { glob := e.state.glob, loc := σ.loc })) →
      WpD F Γ (.call p args) Q σ
  /-- `x := p(args)` by contract: as `call`, and every admitted exit
      carries a value, which `x` receives. -/
  | lcall {Q σ x p args vs proc} :
      evalArgs args σ = .ok vs →
      F p = some proc →
      (Γ p).pre (σ.glob, vs) →
      (∀ e, (Γ p).post (σ.glob, vs) e →
        ∃ v, e.retVal = some v ∧ Q (.ok { glob := e.state.glob, loc := upd σ.loc x v })) →
      WpD F Γ (.lcall x p args) Q σ

/-! ## Contract tables and programs -/

/-- A contract table is valid when every procedure's body derives its
    contract from the entry state of every call its precondition admits,
    assuming every contract of the table (the recursion rule). -/
def Valid (F : ProcTable) (Γ : Contracts) : Prop :=
  ∀ p proc (i : InitialState), F p = some proc → (Γ p).pre i →
    WpD F Γ proc.body ((Γ p).post i) (calleeEntry i.1 proc i.2)

/-- A program has a derivation under `Γ` when `main` exists and its body
    derives the postcondition from every entry state the precondition
    admits. -/
def ProgramWp (Γ : Contracts) (s : Spec) (prog : Program) : Prop :=
  ∃ proc, findProc prog.procs prog.main = some proc ∧
    ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
      WpD prog.table Γ proc.body (s.post σ₀) σ₀

/-- A procedure has a derivation of `s` under `Γ`: it exists, and its body
    derives `s` from every entry state `ProcHolds` quantifies over. -/
def ProcWp (Γ : Contracts) (s : Contract) (F : ProcTable) (p : PName) : Prop :=
  ∃ proc, F p = some proc ∧
    ∀ i : InitialState, i.2.length = proc.params.length → s.pre i →
      WpD F Γ proc.body (s.post i) (calleeEntry i.1 proc i.2)

/-! ## The task statement -/

/-- **The task statement**: a proof of `prog` in this method
    exists.  Some contract table `Γ` is valid (every procedure's body
    derives its contract under `Γ`, recursion allowed) and `main`'s body
    derives the postcondition, under `Γ`, from every entry state the
    precondition admits.  Both halves are `WpD` derivations; nothing
    here mentions the semantics beyond what the rules contain.
    Equivalent to `Holds s prog` (`programProvable_iff_holds`,
    `LHL/WP/WPSoundAndComplete.lean`). -/
def ProgramProvable (s : Spec) (prog : Program) : Prop :=
  ∃ Γ : Contracts, Valid prog.table Γ ∧ ProgramWp Γ s prog

end LHL.WP
