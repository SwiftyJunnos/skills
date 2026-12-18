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
  A program proved in rely-guarantee: the task predicate of the logic.

  `ProgramProvable s P` says that a rely-guarantee derivation of the
  program exists: some ghost type, contract table, rely, guarantee and
  precondition family `Pm` such that the table is valid (`Valid`: each
  procedure body derives each of its specifications), every entry state
  the specification admits has a ghost value in `Pm`, and `main` derives
  the specification's postcondition from it.  These are exactly the
  premises of `Triple.cholds`, so `programProvable_cholds` gives the
  trusted `CHolds s P`.

  The definition mentions only the logic (`Triple`, `Valid`, the views
  and actions of `RG/Assn.lean`) and the program's entry states.  A
  derivation applies the rules of `RG/Rules.lean`, `RG/Par.lean` and
  `RG/Call.lean`; an atomic block's premise (`AtomicPost`, Core's
  sequential safety of its body) comes from a WP derivation of the body
  through `AtomicPost.of_wp`, which is `LHL.WP.sound`.
-/
import LHLConc.RG.Call
import LHL.WP.WPSoundAndComplete

namespace LHL.Conc.RG

open LHL LHL.Conc

/-- A rely-guarantee derivation of the program `P` against `s` exists:
    the premises of `Triple.cholds`, for some ghost type, contract table,
    rely, guarantee and precondition family. -/
def ProgramProvable (s : CSpec) (P : CProgram) : Prop :=
  ∃ (Gh : Type) (Γ : RGTable Gh) (Rl Gu : Act Gh) (Pm : State → GAssn Gh),
    Valid P.table Γ ∧
    (∀ σ₀, P.IsEntryState σ₀ → s.pre σ₀ → ∃ g, Pm σ₀ g σ₀) ∧
    (∀ σ₀, P.IsEntryState σ₀ → s.pre σ₀ →
      Triple P.table Γ Rl Gu (Pm σ₀) P.main (fun _ => s.post σ₀) (fun _ _ => s.post σ₀))

/-- **Soundness**: a program with a rely-guarantee derivation meets its
    specification. -/
theorem programProvable_cholds {s : CSpec} {P : CProgram} (h : ProgramProvable s P) :
    CHolds s P := by
  obtain ⟨_, _, Rl, Gu, Pm, hΓ, hinit, hmain⟩ := h
  exact Triple.cholds (Rl := Rl) (Gu := Gu) hΓ Pm hinit hmain

/-- An atomic body's premise from a WP derivation of the body under a
    valid sequential contract table (`LHL.WP.sound`).  A body without
    calls can take any table, e.g. `fun _ => Contract.unusable`, whose
    validity is immediate (no precondition holds). -/
theorem AtomicPost.of_wp {Gh : Type} {F : ProcTable} {Γ : Contracts} {Gu : Act Gh} {c : Cmd}
    {Q : GAssn Gh} {R : Option Int → GAssn Gh} {g : Gh} {σ : State}
    (hΓ : LHL.WP.Valid F Γ) (d : LHL.WP.WpD F Γ c (ExitPost Gu Q R g σ) σ) :
    AtomicPost F Gu c Q R g σ :=
  LHL.WP.sound hΓ d

end LHL.Conc.RG
