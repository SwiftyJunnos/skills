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
  What makes the rules usable, and no more (`concurrency/RG.md`, "Tactics").

  Leanified's `RG/Tactic.lean` (3,243 lines) automates whole derivations:
  per-statement rule application with evaluation, guarantee and post
  checks, stability by registered lemmas, invariants kept folded, thread
  indices split.  Its two programs ported here (the on-the-fly collector
  and parallel quicksort) apply the rules by hand (`Triple.seq`,
  `Triple.assign`, `Triple.atomic`, ...), with `rg_seq` the one tactic
  the quicksort proof uses.  So this file keeps:

  - `rg_seq [M₁, …, Mₖ]`: split a sequence of `k + 1` statements
    (`CCmd.seq`, nested to the right, as `;;;` parses and as `Cmd.toC`
    embeds a `;;` sequence) at the middle assertions `M₁ … Mₖ`.
  - `rg_step`: apply the rule of the statement in the goal (a basic
    command, a call included; a test, a loop, an atomic block, an
    `await`), its premises left
    as goals in the rule's order (stability first); for tests and loops
    the branch assertions are left as metavariables the next goals fix.
  - `rg_if P₁ P₂`, `rg_while P₁`: a test, a loop, with the branch (body)
    preconditions named; the loop's invariant is the goal's
    precondition.
  - `rg_simp`, `rg_simp at h`, `rg_simp [lemmas]`: `simp` with the
    views and state updates unfolded (`State.withGlob`, `updLocal`,
    `updGVar`, `updArr`, `upd`, `calleeEntry`, `assignParams`, the
    notation's `σ.lv`, `σ.gv`, `σ.arr`), so that names compare and reads
    of updated states compute.
  - `rg_stable`: close a stability goal by `Stable.bot`, `Stable.const`,
    an assumption, or by unfolding: introduce the rely step and
    `simp_all` with `rg_simp`'s set.  What it cannot close it leaves
    unfolded.
  - `rg_eval`: an evaluation `evalExpr e σ = .ok v` (or `evalBExpr`,
    `evalArgs`) by computation, then by `rg_simp` with Core's evaluation
    equations; array reads in bounds go through `LHL.Lib.evalExpr_aread_of_lt`.
-/
import LHLConc.RG.Call
import LHL.Lib.Eval
import LHL.Notation

namespace LHL.Conc.RG

open LHL LHL.Conc

@[simp] theorem _root_.LHL.State.withGlob_glob (σ : State) (γ : GlobalState) :
    (σ.withGlob γ).glob = γ := rfl

@[simp] theorem _root_.LHL.State.withGlob_loc (σ : State) (γ : GlobalState) :
    (σ.withGlob γ).loc = σ.loc := rfl

/-- `simp` with the views and the state updates unfolded. -/
syntax "rg_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? :
  tactic

macro_rules
  | `(tactic| rg_simp $[[$ls,*]]? $[$loc]?) => do
      let ls : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) :=
        match ls with
        | some ls => ls.getElems
        | none => #[]
      `(tactic| simp [State.withGlob, State.updLocal, State.updGVar, State.updArr, upd,
          calleeEntry, assignParams, LHL.State.lv, LHL.State.gv, LHL.State.arr,
          LHL.GlobalState.gv, LHL.GlobalState.arr, $ls,*] $[$loc]?)

/-- Split a right-nested sequence at the given middle assertions. -/
syntax "rg_seq" " [" term,* "]" : tactic

macro_rules
  | `(tactic| rg_seq []) => `(tactic| skip)
  | `(tactic| rg_seq [$m]) =>
      `(tactic| refine Triple.seq (M := $m) ?_ ?_)
  | `(tactic| rg_seq [$m, $ms,*]) =>
      `(tactic| (refine Triple.seq (M := $m) ?_ ?_); rotate_left; rg_seq [$ms,*]; rotate_right)

/-- Apply the rule of the statement in the goal. -/
macro "rg_step" : tactic =>
  `(tactic| first
    | refine Triple.skip ?_ ?_
    | refine Triple.lassign ?_ ?_
    | refine Triple.gassign ?_ ?_
    | refine Triple.store ?_ ?_
    | refine Triple.havocL ?_ ?_
    | refine Triple.havocG ?_ ?_
    | refine Triple.assert ?_ ?_
    | refine Triple.assume ?_ ?_
    | refine Triple.ret ?_ ?_ ?_
    | refine Triple.retv ?_ ?_ ?_
    | refine Triple.call ?_ ?_
    | refine Triple.lcall ?_ ?_
    | apply Triple.ite
    | apply Triple.whileDo
    | refine Triple.atomic ?_ ?_ ?_
    | refine Triple.await ?_ ?_ ?_)

/-- A test with named branch preconditions. -/
macro "rg_if" P₁:term:max P₂:term:max : tactic =>
  `(tactic| refine Triple.ite (P₁ := $P₁) (P₂ := $P₂) ?_ ?_ ?_ ?_)

/-- A loop whose invariant is the goal's precondition, with the named body
    precondition. -/
macro "rg_while" P₁:term:max : tactic =>
  `(tactic| refine Triple.whileDo (P₁ := $P₁) ?_ ?_ ?_)

/-- Close a stability goal where it is routine. -/
macro "rg_stable" : tactic =>
  `(tactic| first
    | exact Stable.bot
    | exact Stable.const _
    | assumption
    | (intro _ _ _ _ _ _; rg_simp at *; done)
    | (intro _ _ _ _ _ _; rg_simp at *))

/-- An evaluation, by computation, else by unfolding. -/
macro "rg_eval" : tactic =>
  `(tactic| first
    | rfl
    | (rg_simp [evalExpr, evalBExpr, evalArgs, IntBinOp.apply, IntUnOp.apply, IntCmpOp.apply];
       done))

end LHL.Conc.RG
