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
  LHLConc semantics: TRUSTED; NEVER EDIT TO MAKE A PROOF PASS.

  The interleaving semantics of `CCmd`, and what it means for a
  concurrent program to meet a specification.  Definitions only.

  ## Threads and their state

  A thread runs on a release `State` `⟨glob, loc⟩`: `glob` is the shared
  state (global scalars and arrays), `loc` the thread's own locals.  A
  `par` node keeps each branch's locals; a branch's step is computed on
  the view `⟨glob, its locals⟩`, its new `glob` goes back to the parent,
  its new locals stay in the node.  A call keeps the caller's locals in a
  `frame` node and runs the callee on `calleeEntry`, as `BigStep` does;
  the frame lives in the calling thread's term, so two threads can run
  one procedure at once, each with its own frames, and a procedure may
  call itself.

  ## Steps

  A thread's runtime term (`Rt`) nests the `par` nodes it has started
  and the calls it has entered.  One step (`CStep`) is one basic command
  (`BCmd`, of the thread or of a procedure body it runs: a body `c` runs
  as `c.toC`), one guard of a conditional or a loop, one unfolding of a
  sequence, one call entry or exit, one fork or join, or one whole atomic
  block; expressions evaluate in one step.  A step goes on
  (`StepRes.next`) or faults (`StepRes.fault`); a fault ends the whole
  program, whichever thread took it.  Some terms have no step: a finished thread; and, in the
  current view, `assume b` and `await b then c` with `b` false, and an
  atomic block (or an `await` body) with no terminating execution.  Such
  a thread waits: it may have a step later, once other threads have
  changed the shared state (so `assume` on shared state is a wait, as
  `await b then skip`; on locals only, nobody else can change it and the
  thread is stuck for good, `BigStep`'s discard).

  ## Outcomes and specifications

  `Reach` collects the outcomes of complete executions: a final state
  when every thread has ended, or a fault.  An execution that stops with
  an unfinished thread (a deadlock, a false `assume`, an atomic block
  with no terminating execution) or that diverges has no outcome: it
  owes nothing, as a divergent or `assume`-discarded run under `BigStep`.
  `CHolds` is `Holds` over every interleaving.

  `LHLConc/Adequacy.lean` checks the rules against `BigStep` on
  sequential commands (`Cmd.toC`).
  Ported from Leanified's `LeanifiedHL/Lang/Conc/Semantics.lean`.
-/
import LHLConc.Syntax

namespace LHL.Conc

open LHL

/-! ## Runtime terms -/

/-- A running thread: the command still to run, with the `par` nodes it
    has started and the calls it has entered nested inside. -/
inductive Rt where
  /-- Not yet started. -/
  | src (c : CCmd)
  /-- Running the first part; the command after it is still source. -/
  | seq (r : Rt) (c : CCmd)
  /-- Returned, with a value or without: by `ret`, `retv e`, or an atomic
      block that returned.  Skips the rest of the code, out to the
      enclosing call (which takes the value) or to the end of the thread
      (which drops it). -/
  | ret (mv : Option Int)
  /-- Running a callee.  `ℓ` is the caller's locals, put back when the
      callee ends; `dst = some x` for `x := call p(…)`, which stores the
      returned value in `x`, `none` for `call p(…)`. -/
  | frame (dst : Option Var) (ℓ : Var → Int) (r : Rt)
  /-- Two threads, each with its locals. -/
  | par (ℓ₁ : Var → Int) (r₁ : Rt) (ℓ₂ : Var → Int) (r₂ : Rt)

/-- Finished: fallen off the end (`skip`), or returned. -/
def Rt.isDone : Rt → Bool
  | .src (.basic .skip) => true
  | .ret _ => true
  | _ => false

/-- What one step leads to. -/
inductive StepRes where
  /-- The thread goes on as `r`, its view now `σ`. -/
  | next (r : Rt) (σ : State)
  /-- A fault: the whole program ends with it. -/
  | fault (k : Fault)

/-- A step in context: the term changes, a fault passes through. -/
def StepRes.mapRt (f : Rt → Rt) : StepRes → StepRes
  | .next r σ => .next (f r) σ
  | .fault k => .fault k

/-- A branch's step seen from its parent, whose view is `σ`: the parent
    takes the branch's new shared state and keeps its own locals; the
    branch keeps its new locals (`place` puts term and locals back). -/
def StepRes.inPar (σ : State) (place : Rt → (Var → Int) → Rt) : StepRes → StepRes
  | .next r σ' => .next (place r σ'.loc) { glob := σ'.glob, loc := σ.loc }
  | .fault k => .fault k

/-- An atomic block's `BigStep` outcome as one step: fallen off its end,
    returned (the thread then returns), or a fault. -/
def StepRes.ofBigStep : Except Fault Exit → StepRes
  | .ok (.ok σ') => .next (.src (.basic .skip)) σ'
  | .ok (.ret mv σ') => .next (.ret mv) σ'
  | .error k => .fault k

/-- The end of a call whose callee finished with value `mv` (`none`
    when it fell off its end or ran `ret`) and globals `γ`: the caller
    goes on with `γ` and its own locals `ℓ`, the value stored in `x` for
    `x := call p(…)`; `BigStep`'s `call_ok`, `lcall_ok`, `lcall_noval`. -/
def returnTo (dst : Option Var) (ℓ : Var → Int) (γ : GlobalState)
    (mv : Option Int) : StepRes :=
  match dst, mv with
  | none, _ => .next (.src (.basic .skip)) { glob := γ, loc := ℓ }
  | some x, some v => .next (.src (.basic .skip)) { glob := γ, loc := upd ℓ x v }
  | some _, none => .fault .noReturnValue

/-! ## Steps -/

/-- `CStep F r σ res`: the thread `r`, whose view is `σ`, takes one step
    to `res`; `F` is the program's procedure table. -/
inductive CStep (F : ProcTable) : Rt → State → StepRes → Prop where
  -- ### Basic commands, one step each, as `BigStep` runs them
  | lassign_ok {x e σ v} :
      evalExpr e σ = .ok v →
      CStep F (.src (.basic (.lassign x e))) σ (.next (.src (.basic .skip)) (σ.updLocal x v))
  | lassign_err {x e σ k} :
      evalExpr e σ = .error k →
      CStep F (.src (.basic (.lassign x e))) σ (.fault k)
  | gassign_ok {gx e σ v} :
      evalExpr e σ = .ok v →
      CStep F (.src (.basic (.gassign gx e))) σ (.next (.src (.basic .skip)) (σ.updGVar gx v))
  | gassign_err {gx e σ k} :
      evalExpr e σ = .error k →
      CStep F (.src (.basic (.gassign gx e))) σ (.fault k)
  | store_ok {ga idx val σ i v} :
      evalExpr idx σ = .ok i →
      evalExpr val σ = .ok v →
      0 ≤ i →
      i.toNat < (σ.glob.arrs ga).length →
      CStep F (.src (.basic (.store ga idx val))) σ
        (.next (.src (.basic .skip)) (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v)))
  | store_oob {ga idx val σ i v} :
      evalExpr idx σ = .ok i →
      evalExpr val σ = .ok v →
      ¬ (0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length) →
      CStep F (.src (.basic (.store ga idx val))) σ (.fault .writeOutOfBounds)
  | store_err_idx {ga idx val σ k} :
      evalExpr idx σ = .error k →
      CStep F (.src (.basic (.store ga idx val))) σ (.fault k)
  | store_err_val {ga idx val σ i k} :
      evalExpr idx σ = .ok i →
      evalExpr val σ = .error k →
      CStep F (.src (.basic (.store ga idx val))) σ (.fault k)
  | havocL {x σ} (v : Int) :
      CStep F (.src (.basic (.havocL x))) σ (.next (.src (.basic .skip)) (σ.updLocal x v))
  | havocG {gx σ} (v : Int) :
      CStep F (.src (.basic (.havocG gx))) σ (.next (.src (.basic .skip)) (σ.updGVar gx v))
  | assert_ok {b σ} :
      evalBExpr b σ = .ok true →
      CStep F (.src (.basic (.assert b))) σ (.next (.src (.basic .skip)) σ)
  | assert_false {b σ} :
      evalBExpr b σ = .ok false →
      CStep F (.src (.basic (.assert b))) σ (.fault .assertionFailed)
  | assert_err {b σ k} :
      evalBExpr b σ = .error k →
      CStep F (.src (.basic (.assert b))) σ (.fault k)
  /-- `assume b` with `b` false has no step in this view (it waits,
      `LANGUAGE.md` C3). -/
  | assume_ok {b σ} :
      evalBExpr b σ = .ok true →
      CStep F (.src (.basic (.assume b))) σ (.next (.src (.basic .skip)) σ)
  | assume_err {b σ k} :
      evalBExpr b σ = .error k →
      CStep F (.src (.basic (.assume b))) σ (.fault k)
  | ret {σ} :
      CStep F (.src (.basic .ret)) σ (.next (.ret none) σ)
  | retv_ok {e σ v} :
      evalExpr e σ = .ok v →
      CStep F (.src (.basic (.retv e))) σ (.next (.ret (some v)) σ)
  | retv_err {e σ k} :
      evalExpr e σ = .error k →
      CStep F (.src (.basic (.retv e))) σ (.fault k)
  /-- Enter `p`: the callee's body runs, as `proc.body.toC`, on
      `calleeEntry` under a `frame` holding the caller's locals. -/
  | call {p args σ vs proc} :
      evalArgs args σ = .ok vs →
      F p = some proc →
      CStep F (.src (.basic (.call p args))) σ
        (.next (.frame none σ.loc (.src proc.body.toC)) (calleeEntry σ.glob proc vs))
  | call_err_args {p args σ k} :
      evalArgs args σ = .error k →
      CStep F (.src (.basic (.call p args))) σ (.fault k)
  | call_undef {p args σ vs} :
      evalArgs args σ = .ok vs →
      F p = none →
      CStep F (.src (.basic (.call p args))) σ (.fault .undefinedProcedure)
  | lcall {x p args σ vs proc} :
      evalArgs args σ = .ok vs →
      F p = some proc →
      CStep F (.src (.basic (.lcall x p args))) σ
        (.next (.frame (some x) σ.loc (.src proc.body.toC)) (calleeEntry σ.glob proc vs))
  | lcall_err_args {x p args σ k} :
      evalArgs args σ = .error k →
      CStep F (.src (.basic (.lcall x p args))) σ (.fault k)
  | lcall_undef {x p args σ vs} :
      evalArgs args σ = .ok vs →
      F p = none →
      CStep F (.src (.basic (.lcall x p args))) σ (.fault .undefinedProcedure)
  -- ### Sequence, conditional, loop
  | seq {c₁ c₂ σ} :
      CStep F (.src (.seq c₁ c₂)) σ (.next (.seq (.src c₁) c₂) σ)
  | ite_true {b c₁ c₂ σ} :
      evalBExpr b σ = .ok true →
      CStep F (.src (.ite b c₁ c₂)) σ (.next (.src c₁) σ)
  | ite_false {b c₁ c₂ σ} :
      evalBExpr b σ = .ok false →
      CStep F (.src (.ite b c₁ c₂)) σ (.next (.src c₂) σ)
  | ite_err {b c₁ c₂ σ k} :
      evalBExpr b σ = .error k →
      CStep F (.src (.ite b c₁ c₂)) σ (.fault k)
  | while_true {b c σ} :
      evalBExpr b σ = .ok true →
      CStep F (.src (.whileDo b c)) σ (.next (.seq (.src c) (.whileDo b c)) σ)
  | while_false {b c σ} :
      evalBExpr b σ = .ok false →
      CStep F (.src (.whileDo b c)) σ (.next (.src (.basic .skip)) σ)
  | while_err {b c σ k} :
      evalBExpr b σ = .error k →
      CStep F (.src (.whileDo b c)) σ (.fault k)
  -- ### Threads and synchronisation
  /-- Fork: both branches start with a copy of the parent's locals. -/
  | par {c₁ c₂ σ} :
      CStep F (.src (.par c₁ c₂)) σ (.next (.par σ.loc (.src c₁) σ.loc (.src c₂)) σ)
  /-- The whole block in one step, by `BigStep`.  A block with no
      terminating execution from this view has no step in it. -/
  | atomic {c σ o} :
      BigStep F c σ o →
      CStep F (.src (.atomic c)) σ (StepRes.ofBigStep o)
  /-- Only when the guard holds; while it is false there is no step. -/
  | await {b c σ o} :
      evalBExpr b σ = .ok true →
      BigStep F c σ o →
      CStep F (.src (.await b c)) σ (StepRes.ofBigStep o)
  | await_err {b c σ k} :
      evalBExpr b σ = .error k →
      CStep F (.src (.await b c)) σ (.fault k)
  -- ### Contexts
  | seqStep {r c σ res} :
      CStep F r σ res →
      CStep F (.seq r c) σ (res.mapRt (.seq · c))
  | seqDone {c σ} :
      CStep F (.seq (.src (.basic .skip)) c) σ (.next (.src c) σ)
  /-- A return skips the rest, out to the enclosing call or thread end. -/
  | seqRet {mv c σ} :
      CStep F (.seq (.ret mv) c) σ (.next (.ret mv) σ)
  | frameStep {dst ℓ r σ res} :
      CStep F r σ res →
      CStep F (.frame dst ℓ r) σ (res.mapRt (.frame dst ℓ ·))
  /-- The callee fell off its end: back to the caller, no value. -/
  | frameDone {dst ℓ σ} :
      CStep F (.frame dst ℓ (.src (.basic .skip))) σ (returnTo dst ℓ σ.glob none)
  /-- The callee returned: back to the caller, with the value if any. -/
  | frameRet {dst ℓ mv σ} :
      CStep F (.frame dst ℓ (.ret mv)) σ (returnTo dst ℓ σ.glob mv)
  | parLeft {ℓ₁ r₁ ℓ₂ r₂ σ res} :
      CStep F r₁ { glob := σ.glob, loc := ℓ₁ } res →
      CStep F (.par ℓ₁ r₁ ℓ₂ r₂) σ (res.inPar σ (fun r ℓ => .par ℓ r ℓ₂ r₂))
  | parRight {ℓ₁ r₁ ℓ₂ r₂ σ res} :
      CStep F r₂ { glob := σ.glob, loc := ℓ₂ } res →
      CStep F (.par ℓ₁ r₁ ℓ₂ r₂) σ (res.inPar σ (fun r ℓ => .par ℓ₁ r₁ ℓ r))
  /-- Join, once both branches have finished: the parent goes on with
      the left branch's locals, the left branch being the parent's own
      continuation (the right one's are dropped). -/
  | parDone {ℓ₁ r₁ ℓ₂ r₂ σ} :
      r₁.isDone = true →
      r₂.isDone = true →
      CStep F (.par ℓ₁ r₁ ℓ₂ r₂) σ (.next (.src (.basic .skip)) { glob := σ.glob, loc := ℓ₁ })

/-! ## Complete executions -/

/-- `Reach F r σ o`: some execution of `r` from `σ` ends with `o`: a
    final state once the thread has finished, or a fault.  An execution
    that stops with an unfinished thread, or diverges, ends with nothing. -/
inductive Reach (F : ProcTable) : Rt → State → Except Fault State → Prop where
  | done {r σ} :
      r.isDone = true →
      Reach F r σ (.ok σ)
  | step {r σ r' σ' o} :
      CStep F r σ (.next r' σ') →
      Reach F r' σ' o →
      Reach F r σ o
  | fault {r σ k} :
      CStep F r σ (.fault k) →
      Reach F r σ (.error k)

/-- No execution of `r` from `σ` faults, and every one that ends does so
    in a state satisfying `Q`: `Safe` over every interleaving. -/
def CSafe (F : ProcTable) (r : Rt) (σ : State) (Q : State → Prop) : Prop :=
  ∀ o, Reach F r σ o → ∃ σ', o = .ok σ' ∧ Q σ'

/-! ## Programs -/

/-- An entry state of a concurrent program, as `IsEntryState` for a
    sequential one: locals all zero, global scalars arbitrary, and each
    declared array with arbitrary contents and the length its size
    expression evaluates to in those globals (a size that faults, or is
    negative, gives an empty array).  Undeclared arrays are empty. -/
def CProgram.IsEntryState (P : CProgram) (σ : State) : Prop :=
  ∃ (gv : GVar → Int) (contents : GAVar → List Int),
    σ = { glob := { vars := gv, arrs := contents }, loc := fun _ => 0 } ∧
    ∀ ga, (contents ga).length =
      match findSize P.arrays ga with
      | some e =>
          match evalExpr e σ with
          | .ok v => v.toNat
          | .error _ => 0
      | none => 0

/-- `CHolds s P`: from every entry state the precondition admits, no
    interleaving of `main` faults, and every interleaving that ends (all
    threads finished) ends in a state the postcondition relates to the
    entry state. -/
def CHolds (s : CSpec) (P : CProgram) : Prop :=
  ∀ σ₀, P.IsEntryState σ₀ → s.pre σ₀ →
    CSafe P.table (.src P.main) σ₀ (s.post σ₀)

end LHL.Conc
