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
  The metatheory of the weakest-precondition method (untrusted; nothing
  is trusted beyond `LHL.Core`).  `LHL/WP/WPHelpers.lean` does not
  import it (`LHL/Tests/WPScope.lean`).

  * Soundness against `Safe`: `sound` (under a valid table), and its
    corollaries `procHolds_of_valid`, `procHolds_of_procWp`,
    `holds_of_programWp`, `procHolds_of_specs`, `holds_of_specs`.  The
    one induction on the big-step run (`sound_run`) is done under a
    *discharged* table (`Discharged`: each contract met by a derivation
    or semantically), of which a valid table is the special case.
  * Relative completeness: `complete` (every safe command derives under
    the exact contracts `ExactContracts F`, `LHL/Logic/Contracts.lean`),
    `exact_valid`, `safe_iff`, `holds_iff_programWp`, `holds_iff_exists`,
    `procHolds_iff_procWp`.  No well-formedness hypothesis: `Safe`
    already rules out every fault, the call of an undefined procedure
    included.  Assertions are Lean propositions, so the semantic weakest
    precondition is expressible: the proof uses `Safe` itself as the
    intermediate assertion of `seq` and as the loop invariant.
  * The task statement: `programProvable_iff_holds`.
  * Mixed tables (a contract proved by another method stands in for a
    derivation): `sound_discharged`, `SpecDischarged`,
    `procHolds_of_specs_discharged`, `holds_of_specs_discharged`; calls
    through the callee's body under the exact contracts:
    `WpD.call_exact`, `WpD.lcall_exact`.

  The soundness proof inducts on the big-step run and inverts the
  derivation by `cases` at each step.  The induction hypothesis for a
  callee's body is what validity of the table feeds, which handles
  recursion without any measure; for a loop, the run of the remaining
  iterations is a sub-run.
-/

import LHL.WP.WPHelpers
import LHL.Logic.Contracts

namespace LHL.WP

variable {F : ProcTable} {Γ : Contracts}

/-! ## Soundness -/

/-- A contract table is discharged when each contract is met, from the
    entry state of every call its precondition admits, either by a
    derivation under the table (as in `Valid`) or semantically (`Safe`,
    for instance from a `ProcHolds` proved by another method).  Every
    valid table is discharged. -/
def Discharged (F : ProcTable) (Γ : Contracts) : Prop :=
  ∀ p proc (i : InitialState), F p = some proc → (Γ p).pre i →
    WpD F Γ proc.body ((Γ p).post i) (calleeEntry i.1 proc i.2) ∨
    Safe F proc.body (calleeEntry i.1 proc i.2) ((Γ p).post i)

theorem Valid.discharged (hΓ : Valid F Γ) : Discharged F Γ :=
  fun p proc i hp hpre => .inl (hΓ p proc i hp hpre)

/-- A discharged contract is met, whichever way it was discharged; the
    derivation case is the induction hypothesis on the body's run. -/
private theorem body_meets (hΓ : Discharged F Γ) {p : PName} {proc : Proc} {i : InitialState}
    {o : Except Fault Exit} (hp : F p = some proc) (hpre : (Γ p).pre i)
    (run : BigStep F proc.body (calleeEntry i.1 proc i.2) o)
    (ih : ∀ Q, WpD F Γ proc.body Q (calleeEntry i.1 proc i.2) → ∃ e, o = .ok e ∧ Q e) :
    ∃ e, o = .ok e ∧ (Γ p).post i e := by
  rcases hΓ p proc i hp hpre with d | hs
  · exact ih _ d
  · exact hs o run

private theorem sound_run (hΓ : Discharged F Γ) {c : Cmd} {σ : State} {o : Except Fault Exit}
    (run : BigStep F c σ o) :
    ∀ Q, WpD F Γ c Q σ → ∃ e, o = .ok e ∧ Q e := by
  induction run with
  | skip => intro _ d; cases d with | skip h => exact ⟨_, rfl, h⟩
  | lassign_ok he =>
      intro _ d; cases d with
      | lassign he' h => rw [he] at he'; cases he'; exact ⟨_, rfl, h⟩
  | lassign_err he =>
      intro _ d; cases d with | lassign he' _ => rw [he] at he'; cases he'
  | gassign_ok he =>
      intro _ d; cases d with
      | gassign he' h => rw [he] at he'; cases he'; exact ⟨_, rfl, h⟩
  | gassign_err he =>
      intro _ d; cases d with | gassign he' _ => rw [he] at he'; cases he'
  | store_ok hi hv =>
      intro _ d; cases d with
      | store hi' hv' _ _ h =>
          rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'; exact ⟨_, rfl, h⟩
  | store_oob hi hv hn =>
      intro _ d; cases d with
      | store hi' hv' h0 hlt _ =>
          rw [hi] at hi'; cases hi'; exact absurd ⟨h0, hlt⟩ hn
  | store_err_idx hi =>
      intro _ d; cases d with | store hi' _ _ _ _ => rw [hi] at hi'; cases hi'
  | store_err_val hi hv =>
      intro _ d; cases d with
      | store hi' hv' _ _ _ => rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'
  | havocL v => intro _ d; cases d with | havocL h => exact ⟨_, rfl, h v⟩
  | havocG v => intro _ d; cases d with | havocG h => exact ⟨_, rfl, h v⟩
  | assert_ok _ => intro _ d; cases d with | assert _ h => exact ⟨_, rfl, h⟩
  | assert_false hb =>
      intro _ d; cases d with | assert hb' _ => rw [hb] at hb'; cases hb'
  | assert_err hb =>
      intro _ d; cases d with | assert hb' _ => rw [hb] at hb'; cases hb'
  | assume_ok hb =>
      intro _ d; cases d with
      | assume_true _ h => exact ⟨_, rfl, h⟩
      | assume_false hb' => rw [hb] at hb'; cases hb'
  | assume_err hb =>
      intro _ d; cases d with
      | assume_true hb' _ => rw [hb] at hb'; cases hb'
      | assume_false hb' => rw [hb] at hb'; cases hb'
  | ret => intro _ d; cases d with | ret h => exact ⟨_, rfl, h⟩
  | retv_ok he =>
      intro _ d; cases d with
      | retv he' h => rw [he] at he'; cases he'; exact ⟨_, rfl, h⟩
  | retv_err he =>
      intro _ d; cases d with | retv he' _ => rw [he] at he'; cases he'
  | call_err_args ha =>
      intro _ d; cases d with | call ha' _ _ _ => rw [ha] at ha'; cases ha'
  | call_undef ha hp =>
      intro _ d; cases d with
      | call ha' hp' _ _ => rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
  | call_err_body ha hp run ih =>
      intro _ d; cases d with
      | call ha' hp' hpre _ =>
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨_, he, _⟩ := body_meets hΓ hp hpre run ih
          cases he
  | call_ok ha hp run ih =>
      intro _ d; cases d with
      | call ha' hp' hpre hpost =>
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨_, he, h⟩ := body_meets hΓ hp hpre run ih
          cases he
          exact ⟨_, rfl, hpost _ h⟩
  | lcall_err_args ha =>
      intro _ d; cases d with | lcall ha' _ _ _ => rw [ha] at ha'; cases ha'
  | lcall_undef ha hp =>
      intro _ d; cases d with
      | lcall ha' hp' _ _ => rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
  | lcall_err_body ha hp run ih =>
      intro _ d; cases d with
      | lcall ha' hp' hpre _ =>
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨_, he, _⟩ := body_meets hΓ hp hpre run ih
          cases he
  | lcall_ok ha hp run ih =>
      intro _ d; cases d with
      | lcall ha' hp' hpre hpost =>
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨_, he, h⟩ := body_meets hΓ hp hpre run ih
          cases he
          obtain ⟨v, hv, hq⟩ := hpost _ h
          cases hv
          exact ⟨_, rfl, hq⟩
  | lcall_noval ha hp run hnone ih =>
      intro _ d; cases d with
      | lcall ha' hp' hpre hpost =>
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨_, he, h⟩ := body_meets hΓ hp hpre run ih
          cases he
          obtain ⟨v, hv, _⟩ := hpost _ h
          rw [hnone] at hv; cases hv
  | seq_err _ ih =>
      intro _ d; cases d with
      | seq _ d₁ _ => obtain ⟨_, he, _⟩ := ih _ d₁; cases he
  | seq_ret _ ih =>
      intro _ d; cases d with
      | seq _ d₁ _ => obtain ⟨_, he, h⟩ := ih _ d₁; cases he; exact ⟨_, rfl, h⟩
  | seq_ok _ _ ih₁ ih₂ =>
      intro _ d; cases d with
      | seq _ d₁ d₂ => obtain ⟨_, he, h⟩ := ih₁ _ d₁; cases he; exact ih₂ _ (d₂ _ h)
  | ite_err hb =>
      intro _ d; cases d with
      | ite_true hb' _ => rw [hb] at hb'; cases hb'
      | ite_false hb' _ => rw [hb] at hb'; cases hb'
  | ite_true hb _ ih =>
      intro _ d; cases d with
      | ite_true _ d₁ => exact ih _ d₁
      | ite_false hb' _ => rw [hb] at hb'; cases hb'
  | ite_false hb _ ih =>
      intro _ d; cases d with
      | ite_true hb' _ => rw [hb] at hb'; cases hb'
      | ite_false _ d₂ => exact ih _ d₂
  | while_err hb =>
      intro _ d; cases d with
      | whileDo _ hI hg _ _ => obtain ⟨_, hb'⟩ := hg _ hI; rw [hb] at hb'; cases hb'
  | while_false hb =>
      intro _ d; cases d with
      | whileDo _ hI _ _ hexit => exact ⟨_, rfl, hexit _ hI hb⟩
  | while_true_ok hb _ _ ihc ihw =>
      intro _ d; cases d with
      | whileDo I hI hg hbody hexit =>
          obtain ⟨_, he, h⟩ := ihc _ (hbody _ hI hb)
          cases he
          exact ihw _ (.whileDo I h hg hbody hexit)
  | while_true_ret hb _ ih =>
      intro _ d; cases d with
      | whileDo _ hI _ hbody _ =>
          obtain ⟨_, he, h⟩ := ih _ (hbody _ hI hb); cases he; exact ⟨_, rfl, h⟩
  | while_true_err hb _ ih =>
      intro _ d; cases d with
      | whileDo _ hI _ hbody _ =>
          obtain ⟨_, he, _⟩ := ih _ (hbody _ hI hb); cases he

/-- **Soundness**, under a discharged contract table. -/
theorem sound_discharged (hΓ : Discharged F Γ) {c : Cmd} {σ : State} {Q : Exit → Prop}
    (d : WpD F Γ c Q σ) : Safe F c σ Q :=
  fun _ run => sound_run hΓ run _ d

/-- Every contract of a discharged table holds. -/
theorem procHolds_of_discharged (hΓ : Discharged F Γ) {p : PName} {proc : Proc}
    (hp : F p = some proc) : ProcHolds (Γ p) F p := by
  refine ⟨proc, hp, fun i _ hpre => ?_⟩
  rcases hΓ p proc i hp hpre with d | hs
  · exact sound_discharged hΓ d
  · exact hs

theorem holds_of_programWp_discharged {prog : Program} (hΓ : Discharged prog.table Γ)
    {s : Spec} (h : ProgramWp Γ s prog) : Holds s prog := by
  obtain ⟨proc, hp, hd⟩ := h
  exact ⟨proc, hp, fun σ₀ hentry hpre => sound_discharged hΓ (hd σ₀ hentry hpre)⟩

/-- **Soundness**: under a valid contract table, a derivation is safe. -/
theorem sound (hΓ : Valid F Γ) {c : Cmd} {σ : State} {Q : Exit → Prop}
    (d : WpD F Γ c Q σ) : Safe F c σ Q :=
  sound_discharged hΓ.discharged d

/-- Every contract of a valid table holds, for every procedure the table
    defines: mutual recursion, partial correctness. -/
theorem procHolds_of_valid (hΓ : Valid F Γ) {p : PName} {proc : Proc}
    (hp : F p = some proc) : ProcHolds (Γ p) F p :=
  ⟨proc, hp, fun i _ hpre => sound hΓ (hΓ p proc i hp hpre)⟩

theorem procHolds_of_procWp (hΓ : Valid F Γ) {s : Contract} {p : PName}
    (h : ProcWp Γ s F p) : ProcHolds s F p := by
  obtain ⟨proc, hp, hd⟩ := h
  exact ⟨proc, hp, fun i hlen hpre => sound hΓ (hd i hlen hpre)⟩

theorem holds_of_programWp {prog : Program} (hΓ : Valid prog.table Γ) {s : Spec}
    (h : ProgramWp Γ s prog) : Holds s prog := by
  obtain ⟨proc, hp, hd⟩ := h
  exact ⟨proc, hp, fun σ₀ hentry hpre => sound hΓ (hd σ₀ hentry hpre)⟩

/-- **Mutually recursive procedures**: every listed contract holds once
    each body derives it under the table (partial correctness). -/
theorem procHolds_of_specs {specs : List (PName × Contract)}
    (h : ∀ p s, specOf specs p = some s → ProcWp (specContracts F specs) s F p)
    {p : PName} {s : Contract} (hs : specOf specs p = some s) : ProcHolds s F p :=
  procHolds_of_procWp (specContracts_valid h) (h p s hs)

/-- A program from `main`'s derivation under a valid table of
    `Contract`s. -/
theorem holds_of_specs {prog : Program} {specs : List (PName × Contract)}
    (h : ∀ p s, specOf specs p = some s → ProcWp (specContracts prog.table specs) s prog.table p)
    {sp : Spec} (hmain : ProgramWp (specContracts prog.table specs) sp prog) : Holds sp prog :=
  holds_of_programWp (specContracts_valid h) hmain

/-! ## Relative completeness -/

/-- **Completeness**: a safe command derives under the exact contracts. -/
theorem complete {c : Cmd} {σ : State} {Q : Exit → Prop} (h : Safe F c σ Q) :
    WpD F (ExactContracts F) c Q σ := by
  induction c generalizing σ Q with
  | skip => exact .skip (h.post_of .skip)
  | lassign x e =>
      cases he : evalExpr e σ with
      | error k => exact (h.no_error (.lassign_err he)).elim
      | ok v => exact .lassign he (h.post_of (.lassign_ok he))
  | gassign gx e =>
      cases he : evalExpr e σ with
      | error k => exact (h.no_error (.gassign_err he)).elim
      | ok v => exact .gassign he (h.post_of (.gassign_ok he))
  | store ga idx val =>
      cases hi : evalExpr idx σ with
      | error k => exact (h.no_error (.store_err_idx hi)).elim
      | ok i =>
          cases hv : evalExpr val σ with
          | error k => exact (h.no_error (.store_err_val hi hv)).elim
          | ok v =>
              by_cases hb : 0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length
              · exact .store hi hv hb.1 hb.2 (h.post_of (.store_ok hi hv hb.1 hb.2))
              · exact (h.no_error (.store_oob hi hv hb)).elim
  | havocL x => exact .havocL fun v => h.post_of (.havocL v)
  | havocG gx => exact .havocG fun v => h.post_of (.havocG v)
  | assert b =>
      cases hb : evalBExpr b σ with
      | error k => exact (h.no_error (.assert_err hb)).elim
      | ok bv =>
          cases bv with
          | false => exact (h.no_error (.assert_false hb)).elim
          | true => exact .assert hb (h.post_of (.assert_ok hb))
  | assume b =>
      cases hb : evalBExpr b σ with
      | error k => exact (h.no_error (.assume_err hb)).elim
      | ok bv =>
          cases bv with
          | false => exact .assume_false hb
          | true => exact .assume_true hb (h.post_of (.assume_ok hb))
  | ret => exact .ret (h.post_of .ret)
  | retv e =>
      cases he : evalExpr e σ with
      | error k => exact (h.no_error (.retv_err he)).elim
      | ok v => exact .retv he (h.post_of (.retv_ok he))
  | call p args =>
      obtain ⟨vs, proc, ha, hp, hpre⟩ := call_facts h (fun _ => .call_err_args)
        (fun _ => .call_undef) (fun _ _ _ => .call_err_body)
      refine .call ha hp hpre fun e ⟨proc', hp', run⟩ => ?_
      rw [hp] at hp'; cases hp'
      exact h.post_of (.call_ok ha hp run)
  | lcall x p args =>
      obtain ⟨vs, proc, ha, hp, hpre⟩ := call_facts h (fun _ => .lcall_err_args)
        (fun _ => .lcall_undef) (fun _ _ _ => .lcall_err_body)
      refine .lcall ha hp hpre fun e ⟨proc', hp', run⟩ => ?_
      rw [hp] at hp'; cases hp'
      cases hv : e.retVal with
      | none => exact (h.no_error (.lcall_noval ha hp run hv)).elim
      | some v =>
          refine ⟨v, rfl, ?_⟩
          cases e with
          | ok _ => cases hv
          | ret mv σ' =>
              cases hv
              exact h.post_of (.lcall_ok ha hp run)
  | seq c₁ c₂ ih₁ ih₂ =>
      refine .seq (fun τ => Safe F c₂ τ Q) (ih₁ fun o run => ?_) fun τ hτ => ih₂ hτ
      cases o with
      | error k => exact (h.no_error (.seq_err run)).elim
      | ok e =>
          refine ⟨e, rfl, ?_⟩
          cases e with
          | ok τ => exact fun o run₂ => h o (.seq_ok run run₂)
          | ret mv τ => exact (h.post_of (.seq_ret run) : Q (.ret mv τ))
  | ite b c₁ c₂ ih₁ ih₂ =>
      cases hb : evalBExpr b σ with
      | error k => exact (h.no_error (.ite_err hb)).elim
      | ok bv =>
          cases bv with
          | true => exact .ite_true hb (ih₁ fun o run => h o (.ite_true hb run))
          | false => exact .ite_false hb (ih₂ fun o run => h o (.ite_false hb run))
  | whileDo b c ih =>
      refine .whileDo (fun τ => Safe F (.whileDo b c) τ Q) h ?_ ?_ ?_
      · intro τ hτ
        cases hb : evalBExpr b τ with
        | error k => exact (hτ.no_error (.while_err hb)).elim
        | ok bv => exact ⟨bv, rfl⟩
      · intro τ hτ hb
        refine ih fun o run => ?_
        cases o with
        | error k => exact (hτ.no_error (.while_true_err hb run)).elim
        | ok e =>
            refine ⟨e, rfl, ?_⟩
            cases e with
            | ok τ' => exact fun o run₂ => hτ o (.while_true_ok hb run run₂)
            | ret mv τ' => exact (hτ.post_of (.while_true_ret hb run) : Q (.ret mv τ'))
      · intro τ hτ hb
        exact hτ.post_of (.while_false hb)

/-- The exact contracts are valid.  `complete` never assumes validity at
    a call, so this is not circular for recursive procedures. -/
theorem exact_valid (F : ProcTable) : Valid F (ExactContracts F) :=
  fun _ _ _ hp hpre => complete (exact_holds hp hpre)

/-- A program meets its specification iff `main`'s body derives it, under
    the exact contracts, from every admitted entry state. -/
theorem holds_iff_programWp (s : Spec) (prog : Program) :
    Holds s prog ↔ ProgramWp (ExactContracts prog.table) s prog := by
  constructor
  · rintro ⟨proc, hp, h⟩
    exact ⟨proc, hp, fun σ₀ hentry hpre => complete (h σ₀ hentry hpre)⟩
  · exact holds_of_programWp (exact_valid _)

/-- `Holds` iff some valid contract table derives `main`'s body. -/
theorem holds_iff_exists (s : Spec) (prog : Program) :
    Holds s prog ↔ ∃ Γ, Valid prog.table Γ ∧ ProgramWp Γ s prog :=
  ⟨fun h => ⟨_, exact_valid _, (holds_iff_programWp s prog).1 h⟩,
   fun ⟨_, hΓ, h⟩ => holds_of_programWp hΓ h⟩

/-- A procedure meets its contract iff its body derives it, under the
    exact contracts, from every entry state `ProcHolds` quantifies over. -/
theorem procHolds_iff_procWp (s : Contract) (F : ProcTable) (p : PName) :
    ProcHolds s F p ↔ ProcWp (ExactContracts F) s F p := by
  constructor
  · rintro ⟨proc, hp, h⟩
    exact ⟨proc, hp, fun i hlen hpre => complete (h i hlen hpre)⟩
  · exact procHolds_of_procWp (exact_valid _)

/-- `Safe` iff a derivation under the exact contracts. -/
theorem safe_iff (c : Cmd) (σ : State) (Q : Exit → Prop) :
    Safe F c σ Q ↔ WpD F (ExactContracts F) c Q σ :=
  ⟨complete, sound (exact_valid F)⟩

/-! ## The task statement -/

/-- **`ProgramProvable` is `Holds`**: a program has a proof in
    the method iff it meets its specification.  `→` is soundness; `←`
    takes the exact contracts as the table. -/
theorem programProvable_iff_holds (S : Spec) (P : Program) :
    ProgramProvable S P ↔ Holds S P :=
  ⟨fun ⟨_, hΓ, h⟩ => holds_of_programWp hΓ h,
   fun h => ⟨_, exact_valid _, (holds_iff_programWp S P).1 h⟩⟩

/-! ## Tables of `Contract`s with some contracts proved by other methods -/

/-- How one listed contract is discharged: semantically, or by a
    derivation of the body under the table. -/
def SpecDischarged (F : ProcTable) (specs : List (PName × Contract)) (p : PName)
    (s : Contract) : Prop :=
  ProcHolds s F p ∨ ProcWp (specContracts F specs) s F p

/-- A table of `Contract`s whose every listed contract is discharged is
    discharged. -/
theorem specContracts_discharged {specs : List (PName × Contract)}
    (h : ∀ p s, specOf specs p = some s → SpecDischarged F specs p s) :
    Discharged F (specContracts F specs) := by
  intro p proc i hp hpre
  cases hs : specOf specs p with
  | none =>
      exact .inr (specContracts_holds hp hpre fun s hs' => by rw [hs] at hs'; cases hs')
  | some s =>
      rcases h p s hs with hh | ⟨proc', hp', hb⟩
      · exact .inr (specContracts_holds hp hpre fun s' hs' => by
          rw [hs] at hs'; cases hs'; exact hh)
      · rw [specContracts_of hs] at hpre ⊢
        rw [hp] at hp'; cases hp'
        exact .inl (hb i (hpre.1 proc hp) hpre.2)

/-- **Mutually recursive procedures**: every listed contract holds once
    each is discharged, by its body's derivation under the table or by an
    outside `ProcHolds` (partial correctness). -/
theorem procHolds_of_specs_discharged {specs : List (PName × Contract)}
    (h : ∀ p s, specOf specs p = some s → SpecDischarged F specs p s)
    {p : PName} {s : Contract} (hs : specOf specs p = some s) : ProcHolds s F p := by
  rcases h p s hs with hh | ⟨proc, hp, hb⟩
  · exact hh
  · refine ⟨proc, hp, fun i hlen hpre => ?_⟩
    exact sound_discharged (specContracts_discharged h) (hb i hlen hpre)

/-- A program from `main`'s derivation under a discharged table of
    `Contract`s. -/
theorem holds_of_specs_discharged {prog : Program} {specs : List (PName × Contract)}
    (h : ∀ p s, specOf specs p = some s → SpecDischarged prog.table specs p s) {sp : Spec}
    (hmain : ProgramWp (specContracts prog.table specs) sp prog) : Holds sp prog :=
  holds_of_programWp_discharged (specContracts_discharged h) hmain

/-! ## Inline calls under the exact contracts -/

/-- Under the exact contracts, a call can be derived through the callee's
    body instead of a contract. -/
theorem WpD.call_exact {p : PName} {args : List Expr} {vs : List Int} {proc : Proc}
    {Q : Exit → Prop} {σ : State} (ha : evalArgs args σ = .ok vs) (hp : F p = some proc)
    (h : WpD F (ExactContracts F) proc.body (fun e => Q (.ok { glob := e.state.glob, loc := σ.loc }))
      (calleeEntry σ.glob proc vs)) :
    WpD F (ExactContracts F) (.call p args) Q σ := by
  have hs := sound (exact_valid F) h
  refine .call ha hp (fun proc' hp' o run => ?_) fun e ⟨proc', hp', run⟩ => ?_
  · rw [hp] at hp'; cases hp'
    obtain ⟨e, rfl, -⟩ := hs o run
    exact ⟨e, rfl, trivial⟩
  · rw [hp] at hp'; cases hp'
    obtain ⟨_, he, hq⟩ := hs _ run
    cases he; exact hq

/-- `x := p(args)` through the callee's body, under the exact contracts. -/
theorem WpD.lcall_exact {x : Var} {p : PName} {args : List Expr} {vs : List Int}
    {proc : Proc} {Q : Exit → Prop} {σ : State} (ha : evalArgs args σ = .ok vs)
    (hp : F p = some proc)
    (h : WpD F (ExactContracts F) proc.body (fun e => ∃ v, e.retVal = some v ∧
      Q (.ok { glob := e.state.glob, loc := upd σ.loc x v })) (calleeEntry σ.glob proc vs)) :
    WpD F (ExactContracts F) (.lcall x p args) Q σ := by
  have hs := sound (exact_valid F) h
  refine .lcall ha hp (fun proc' hp' o run => ?_) fun e ⟨proc', hp', run⟩ => ?_
  · rw [hp] at hp'; cases hp'
    obtain ⟨e, rfl, -⟩ := hs o run
    exact ⟨e, rfl, trivial⟩
  · rw [hp] at hp'; cases hp'
    obtain ⟨_, he, hq⟩ := hs _ run
    cases he; exact hq

end LHL.WP
