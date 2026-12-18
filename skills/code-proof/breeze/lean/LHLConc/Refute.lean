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
  Refuting a concurrent specification (`CHolds`) from one complete
  execution: a faulting one, or one that ends in a state the
  postcondition rejects, from an entry state the precondition admits.
  The execution is an explicit `Reach` derivation (`Reach.step` per
  `CStep`, `Reach.fault` or `Reach.done` at the end; `Reach.of_steps`
  with `Steps` for runs of a thread, `LHLConc.Lemmas`).  `mkCEntry` is a
  concrete entry state the kernel can reduce (`LHL.Interp.entryOf`),
  proved an entry state by `isEntryState_mkCEntry`.

  For `main := CMD (G "c" ::= 1) ∥ CMD (G "c" ::= 2)` and a postcondition
  `c = 2`, the right thread then the left one (name each step's value,
  `(v := …)`, so the final state is known before the postcondition is
  decided):

      theorem t_not_ok : ¬ CHolds spec prog :=
        LHL.Conc.not_cholds_of_post_mkCEntry (gv := fun _ => 0) (contents := fun _ => [])
          rfl trivial
          (.step .par (.step (.parRight (.gassign_ok (v := 2) rfl))
            (.step (.parLeft (.gassign_ok (v := 1) rfl)) (.step (.parDone rfl rfl) (.done rfl)))))
          (by unfold spec; decide)

  Untrusted: everything here is proved against `LHLConc/Semantics.lean`.
-/
import LHL.Interp.Entry
import LHLConc.Lemmas
import LHLConc.Wf

namespace LHL.Conc

open LHL

/-- The entry state of `P` with global scalars `gv` and array contents
    `contents`. -/
def mkCEntry (P : CProgram) (gv : GVar → Int) (contents : GAVar → List Int) : State :=
  LHL.Interp.entryOf P.arrays gv contents

theorem isEntryState_mkCEntry {P : CProgram} (hsz : P.toProgram.sizesArrayFree = true)
    (gv : GVar → Int) (contents : GAVar → List Int) :
    P.IsEntryState (mkCEntry P gv contents) :=
  LHL.Interp.entryOf_spec hsz gv contents

/-- An execution of `main` that faults, from an admitted entry state,
    refutes `CHolds`. -/
theorem not_cholds_of_fault {s : CSpec} {P : CProgram} {σ₀ : State} {k : Fault}
    (he : P.IsEntryState σ₀) (hpre : s.pre σ₀)
    (h : Reach P.table (.src P.main) σ₀ (.error k)) : ¬ CHolds s P := by
  intro hs
  obtain ⟨_, hk, _⟩ := hs σ₀ he hpre _ h
  cases hk

/-- A complete execution of `main` from an admitted entry state, ending in
    a state the postcondition rejects, refutes `CHolds`. -/
theorem not_cholds_of_post {s : CSpec} {P : CProgram} {σ₀ σ' : State}
    (he : P.IsEntryState σ₀) (hpre : s.pre σ₀)
    (h : Reach P.table (.src P.main) σ₀ (.ok σ')) (hpost : ¬ s.post σ₀ σ') : ¬ CHolds s P := by
  intro hs
  obtain ⟨_, hk, hq⟩ := hs σ₀ he hpre _ h
  cases hk
  exact hpost hq

/-- A faulting execution of `main` from `mkCEntry P gv contents` refutes
    `CHolds`. -/
theorem not_cholds_of_fault_mkCEntry {s : CSpec} {P : CProgram} {gv : GVar → Int}
    {contents : GAVar → List Int} {k : Fault} (hsz : P.toProgram.sizesArrayFree = true)
    (hpre : s.pre (mkCEntry P gv contents))
    (h : Reach P.table (.src P.main) (mkCEntry P gv contents) (.error k)) : ¬ CHolds s P :=
  not_cholds_of_fault (isEntryState_mkCEntry hsz gv contents) hpre h

/-- A complete execution of `main` from `mkCEntry P gv contents`, ending in
    a state the postcondition rejects, refutes `CHolds`. -/
theorem not_cholds_of_post_mkCEntry {s : CSpec} {P : CProgram} {gv : GVar → Int}
    {contents : GAVar → List Int} {σ' : State} (hsz : P.toProgram.sizesArrayFree = true)
    (hpre : s.pre (mkCEntry P gv contents))
    (h : Reach P.table (.src P.main) (mkCEntry P gv contents) (.ok σ'))
    (hpost : ¬ s.post (mkCEntry P gv contents) σ') : ¬ CHolds s P :=
  not_cholds_of_post (isEntryState_mkCEntry hsz gv contents) hpre h hpost

end LHL.Conc
