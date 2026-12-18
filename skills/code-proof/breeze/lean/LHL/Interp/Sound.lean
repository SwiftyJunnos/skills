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
  The reference interpreter `run` (a fuel-bounded executable form of
  `BigStep`, directly on Core's `State`), its soundness (`run_sound`: a
  finished run is a derivation), and the lemmas `not_holds_of_*` /
  `not_procHolds_of_*` built on it.  Every theorem here concludes
  `BigStep …` or `¬ Holds …` / `¬ ProcHolds …`.  Its import closure is
  `LHL.Core` only.

  Untrusted: everything here is proved against `LHL/Core.lean`.

  Choices:

  * **Fuel.**  `run (n+1)` calls itself at fuel `n` for every sub-command,
    loop iteration and procedure body, so the fuel bounds the height of the
    derivation.  `run 0` is `outOfFuel`.
  * **`havoc`: an oracle list.**  `havocL`/`havocG` take the head of the
    oracle list `hs` and continue with its tail; on an empty oracle they take
    `0`.  So `run n F c σ []` is the deterministic interpreter "every havoc
    gives 0", and any finite sequence of havoc choices is reachable.
    Soundness holds for every oracle (`run_sound`); completeness
    (`run_complete`, in `LHL.Interp.Complete`) says every derivation is
    produced by some oracle and enough fuel.
  * **No derivation.**  `assume b` with `b` false has no `BigStep`
    derivation: the run reports `blocked`.  A call of a name the table does
    not define faults `undefinedProcedure`.
-/
import LHL.Core


namespace LHL.Interp

/-- How a fuel-bounded run ends. -/
inductive Outcome (α : Type) where
  /-- The run terminated with this result. -/
  | done (a : α)
  /-- The path has no execution: a false `assume`, or a call of a
      procedure the table does not define. -/
  | blocked
  /-- The fuel ran out. -/
  | outOfFuel
  deriving Inhabited

def Outcome.map {α β : Type} (f : α → β) : Outcome α → Outcome β
  | .done a => .done (f a)
  | .blocked => .blocked
  | .outOfFuel => .outOfFuel

/-- The result of a run: the outcome of `BigStep`, and the unused oracle. -/
abbrev Res := Outcome (Except Fault Exit × List Int)

/-- The reference interpreter.  `hs` is the havoc oracle. -/
def run : Nat → ProcTable → Cmd → State → List Int → Res
  | 0, _, _, _, _ => .outOfFuel
  | n + 1, F, c, σ, hs =>
    match c with
    | .skip => .done (.ok (.ok σ), hs)
    | .lassign x e =>
        match evalExpr e σ with
        | .ok v => .done (.ok (.ok (σ.updLocal x v)), hs)
        | .error k => .done (.error k, hs)
    | .gassign gx e =>
        match evalExpr e σ with
        | .ok v => .done (.ok (.ok (σ.updGVar gx v)), hs)
        | .error k => .done (.error k, hs)
    | .store ga idx val =>
        match evalExpr idx σ with
        | .error k => .done (.error k, hs)
        | .ok i =>
          match evalExpr val σ with
          | .error k => .done (.error k, hs)
          | .ok v =>
            if 0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length then
              .done (.ok (.ok (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))), hs)
            else .done (.error .writeOutOfBounds, hs)
    | .havocL x =>
        match hs with
        | [] => .done (.ok (.ok (σ.updLocal x 0)), [])
        | v :: hs' => .done (.ok (.ok (σ.updLocal x v)), hs')
    | .havocG gx =>
        match hs with
        | [] => .done (.ok (.ok (σ.updGVar gx 0)), [])
        | v :: hs' => .done (.ok (.ok (σ.updGVar gx v)), hs')
    | .assert b =>
        match evalBExpr b σ with
        | .ok true => .done (.ok (.ok σ), hs)
        | .ok false => .done (.error .assertionFailed, hs)
        | .error k => .done (.error k, hs)
    | .assume b =>
        match evalBExpr b σ with
        | .ok true => .done (.ok (.ok σ), hs)
        | .ok false => .blocked
        | .error k => .done (.error k, hs)
    | .ret => .done (.ok (.ret none σ), hs)
    | .retv e =>
        match evalExpr e σ with
        | .ok v => .done (.ok (.ret (some v) σ), hs)
        | .error k => .done (.error k, hs)
    | .call p args =>
        match evalArgs args σ with
        | .error k => .done (.error k, hs)
        | .ok vs =>
          match F p with
          | none => .done (.error .undefinedProcedure, hs)
          | some proc =>
            match run n F proc.body (calleeEntry σ.glob proc vs) hs with
            | .done (.ok e, hs') => .done (.ok (.ok { glob := e.state.glob, loc := σ.loc }), hs')
            | .done (.error k, hs') => .done (.error k, hs')
            | .blocked => .blocked
            | .outOfFuel => .outOfFuel
    | .lcall x p args =>
        match evalArgs args σ with
        | .error k => .done (.error k, hs)
        | .ok vs =>
          match F p with
          | none => .done (.error .undefinedProcedure, hs)
          | some proc =>
            match run n F proc.body (calleeEntry σ.glob proc vs) hs with
            | .done (.ok (.ret (some v) σ'), hs') =>
                .done (.ok (.ok { glob := σ'.glob, loc := upd σ.loc x v }), hs')
            | .done (.ok (.ret none _), hs') => .done (.error .noReturnValue, hs')
            | .done (.ok (.ok _), hs') => .done (.error .noReturnValue, hs')
            | .done (.error k, hs') => .done (.error k, hs')
            | .blocked => .blocked
            | .outOfFuel => .outOfFuel
    | .seq c₁ c₂ =>
        match run n F c₁ σ hs with
        | .done (.ok (.ok σ'), hs') => run n F c₂ σ' hs'
        | .done (.ok (.ret mv σ'), hs') => .done (.ok (.ret mv σ'), hs')
        | .done (.error k, hs') => .done (.error k, hs')
        | .blocked => .blocked
        | .outOfFuel => .outOfFuel
    | .ite b c₁ c₂ =>
        match evalBExpr b σ with
        | .error k => .done (.error k, hs)
        | .ok true => run n F c₁ σ hs
        | .ok false => run n F c₂ σ hs
    | .whileDo b c =>
        match evalBExpr b σ with
        | .error k => .done (.error k, hs)
        | .ok false => .done (.ok (.ok σ), hs)
        | .ok true =>
          match run n F c σ hs with
          | .done (.ok (.ok σ'), hs') => run n F (.whileDo b c) σ' hs'
          | .done (.ok (.ret mv σ'), hs') => .done (.ok (.ret mv σ'), hs')
          | .done (.error k, hs') => .done (.error k, hs')
          | .blocked => .blocked
          | .outOfFuel => .outOfFuel

/-! ## Soundness -/

theorem run_sound : ∀ {n : Nat} {F : ProcTable} {c : Cmd} {σ : State} {hs hs' : List Int}
    {o : Except Fault Exit}, run n F c σ hs = .done (o, hs') → BigStep F c σ o := by
  intro n
  induction n with
  | zero => intro F c σ hs hs' o h; simp [run] at h
  | succ n ih =>
    intro F c σ hs hs' o h
    cases c with
    | skip => simp only [run, Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact .skip
    | lassign x e =>
      simp only [run] at h; split at h <;> simp only [Outcome.done.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, -⟩ := h
      · exact .lassign_ok ‹_›
      · exact .lassign_err ‹_›
    | gassign x e =>
      simp only [run] at h; split at h <;> simp only [Outcome.done.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, -⟩ := h
      · exact .gassign_ok ‹_›
      · exact .gassign_err ‹_›
    | store ga idx val =>
      simp only [run] at h
      split at h
      · simp only [Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact .store_err_idx ‹_›
      · split at h
        · simp only [Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          exact .store_err_val ‹_› ‹_›
        · split at h <;> simp only [Outcome.done.injEq, Prod.mk.injEq] at h <;>
            obtain ⟨rfl, -⟩ := h
          · rename_i hb; exact .store_ok ‹_› ‹_› hb.1 hb.2
          · exact .store_oob ‹_› ‹_› ‹_›
    | havocL x =>
      simp only [run] at h; split at h <;> simp only [Outcome.done.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, -⟩ := h <;> exact .havocL _
    | havocG x =>
      simp only [run] at h; split at h <;> simp only [Outcome.done.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, -⟩ := h <;> exact .havocG _
    | assert b =>
      simp only [run] at h; split at h <;> simp only [Outcome.done.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, -⟩ := h
      · exact .assert_ok ‹_›
      · exact .assert_false ‹_›
      · exact .assert_err ‹_›
    | assume b =>
      simp only [run] at h; split at h <;> simp only [Outcome.done.injEq, Prod.mk.injEq, reduceCtorEq] at h
      · obtain ⟨rfl, -⟩ := h; exact .assume_ok ‹_›
      · obtain ⟨rfl, -⟩ := h; exact .assume_err ‹_›
    | ret => simp only [run, Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact .ret
    | retv e =>
      simp only [run] at h; split at h <;> simp only [Outcome.done.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, -⟩ := h
      · exact .retv_ok ‹_›
      · exact .retv_err ‹_›
    | call p args =>
      simp only [run] at h
      split at h
      · simp only [Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact .call_err_args ‹_›
      · rename_i vs hargs
        split at h
        · rename_i hp
          simp only [Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          exact .call_undef hargs hp
        · rename_i proc hp
          split at h <;> simp only [Outcome.done.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
            obtain ⟨rfl, -⟩ := h
          · exact .call_ok hargs hp (ih ‹_›)
          · exact .call_err_body hargs hp (ih ‹_›)
    | lcall x p args =>
      simp only [run] at h
      split at h
      · simp only [Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact .lcall_err_args ‹_›
      · rename_i vs hargs
        split at h
        · rename_i hp
          simp only [Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          exact .lcall_undef hargs hp
        · rename_i proc hp
          split at h <;> simp only [Outcome.done.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
            obtain ⟨rfl, -⟩ := h
          · exact .lcall_ok hargs hp (ih ‹_›)
          · exact .lcall_noval hargs hp (ih ‹_›) rfl
          · exact .lcall_noval hargs hp (ih ‹_›) rfl
          · exact .lcall_err_body hargs hp (ih ‹_›)
    | seq c₁ c₂ =>
      simp only [run] at h
      split at h
      · exact .seq_ok (ih ‹_›) (ih h)
      · simp only [Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact .seq_ret (ih ‹_›)
      · simp only [Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact .seq_err (ih ‹_›)
      · simp at h
      · simp at h
    | ite b c₁ c₂ =>
      simp only [run] at h
      split at h
      · simp only [Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact .ite_err ‹_›
      · exact .ite_true ‹_› (ih h)
      · exact .ite_false ‹_› (ih h)
    | whileDo b c =>
      simp only [run] at h
      split at h
      · simp only [Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact .while_err ‹_›
      · simp only [Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact .while_false ‹_›
      · rename_i hb
        split at h
        · exact .while_true_ok hb (ih ‹_›) (ih h)
        · simp only [Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          exact .while_true_ret hb (ih ‹_›)
        · simp only [Outcome.done.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          exact .while_true_err hb (ih ‹_›)
        · simp at h
        · simp at h

/-- Without `havoc` choices: the deterministic reading (`havoc` gives `0`)
    as an `Option`, `none` when the run is blocked or out of fuel. -/
def run? (n : Nat) (F : ProcTable) (c : Cmd) (σ : State) : Option (Except Fault Exit) :=
  match run n F c σ [] with
  | .done (o, _) => some o
  | _ => none

theorem run?_sound {n F c σ o} (h : run? n F c σ = some o) : BigStep F c σ o := by
  unfold run? at h
  split at h
  · cases h; exact run_sound ‹_›
  · simp at h

/-! ## Refutation lemmas -/

/-- `true` when a run ends in a fault, or in an exit that `bad` flags. -/
def runRefutes {ε : Type} (r : Outcome (Except Fault ε × List Int)) (bad : ε → Bool) : Bool :=
  match r with
  | .done (.error _, _) => true
  | .done (.ok e, _) => bad e
  | _ => false

/-! ## Refuting `Holds` -/

section Refute

variable {s : Spec} {prog : Program} {proc : Proc} {σ₀ : State}

theorem not_holds_of_bigStep_error {k : Fault}
    (hmain : findProc prog.procs prog.main = some proc) (hentry : IsEntryState prog σ₀)
    (hpre : s.pre σ₀) (h : BigStep prog.table proc.body σ₀ (.error k)) : ¬ Holds s prog := by
  rintro ⟨proc', hproc', hsafe⟩
  rw [hmain] at hproc'; cases hproc'
  obtain ⟨e, he, -⟩ := hsafe σ₀ hentry hpre _ h
  cases he

theorem not_holds_of_bigStep_post {e : Exit}
    (hmain : findProc prog.procs prog.main = some proc) (hentry : IsEntryState prog σ₀)
    (hpre : s.pre σ₀) (h : BigStep prog.table proc.body σ₀ (.ok e)) (hpost : ¬ s.post σ₀ e) :
    ¬ Holds s prog := by
  rintro ⟨proc', hproc', hsafe⟩
  rw [hmain] at hproc'; cases hproc'
  obtain ⟨e', he', hq⟩ := hsafe σ₀ hentry hpre _ h
  cases he'
  exact hpost hq

theorem not_holds_of_run_error {n k hs hs'}
    (hmain : findProc prog.procs prog.main = some proc) (hentry : IsEntryState prog σ₀)
    (hpre : s.pre σ₀) (h : run n prog.table proc.body σ₀ hs = .done (.error k, hs')) :
    ¬ Holds s prog :=
  not_holds_of_bigStep_error hmain hentry hpre (run_sound h)

theorem not_holds_of_run_post {n e hs hs'}
    (hmain : findProc prog.procs prog.main = some proc) (hentry : IsEntryState prog σ₀)
    (hpre : s.pre σ₀) (h : run n prog.table proc.body σ₀ hs = .done (.ok e, hs'))
    (hpost : ¬ s.post σ₀ e) : ¬ Holds s prog :=
  not_holds_of_bigStep_post hmain hentry hpre (run_sound h) hpost

/-- One lemma for both refutations: a run of `main` from an admitted entry
    state that faults, or ends in an exit `bad` flags (and `bad` only flags
    exits the postcondition rejects), refutes `Holds`. -/
theorem not_holds_of_runRefutes {n hs} {bad : Exit → Bool}
    (hmain : findProc prog.procs prog.main = some proc) (hentry : IsEntryState prog σ₀)
    (hpre : s.pre σ₀) (hbad : ∀ e, bad e = true → ¬ s.post σ₀ e)
    (h : runRefutes (run n prog.table proc.body σ₀ hs) bad = true) : ¬ Holds s prog := by
  unfold runRefutes at h
  split at h
  · exact not_holds_of_run_error hmain hentry hpre ‹_›
  · exact not_holds_of_run_post hmain hentry hpre ‹_› (hbad _ h)
  · cases h

end Refute

/-! ## Refuting `ProcHolds` -/

section RefuteProc

variable {s : Contract} {F : ProcTable} {p : PName} {proc : Proc} {γ : GlobalState}
  {vs : List Int}

theorem not_procHolds_of_bigStep_error {k : Fault} (hp : F p = some proc)
    (hlen : vs.length = proc.params.length) (hpre : s.pre (γ, vs))
    (h : BigStep F proc.body (calleeEntry γ proc vs) (.error k)) : ¬ ProcHolds s F p := by
  rintro ⟨proc', hproc', hsafe⟩
  rw [hp] at hproc'; cases hproc'
  obtain ⟨e, he, -⟩ := hsafe (γ, vs) hlen hpre _ h
  cases he

theorem not_procHolds_of_bigStep_post {e : Exit} (hp : F p = some proc)
    (hlen : vs.length = proc.params.length) (hpre : s.pre (γ, vs))
    (h : BigStep F proc.body (calleeEntry γ proc vs) (.ok e)) (hpost : ¬ s.post (γ, vs) e) :
    ¬ ProcHolds s F p := by
  rintro ⟨proc', hproc', hsafe⟩
  rw [hp] at hproc'; cases hproc'
  obtain ⟨e', he', hq⟩ := hsafe (γ, vs) hlen hpre _ h
  cases he'
  exact hpost hq

theorem not_procHolds_of_run_error {n k hs hs'} (hp : F p = some proc)
    (hlen : vs.length = proc.params.length) (hpre : s.pre (γ, vs))
    (h : run n F proc.body (calleeEntry γ proc vs) hs = .done (.error k, hs')) :
    ¬ ProcHolds s F p :=
  not_procHolds_of_bigStep_error hp hlen hpre (run_sound h)

theorem not_procHolds_of_run_post {n e hs hs'} (hp : F p = some proc)
    (hlen : vs.length = proc.params.length) (hpre : s.pre (γ, vs))
    (h : run n F proc.body (calleeEntry γ proc vs) hs = .done (.ok e, hs'))
    (hpost : ¬ s.post (γ, vs) e) : ¬ ProcHolds s F p :=
  not_procHolds_of_bigStep_post hp hlen hpre (run_sound h) hpost

/-- A run of `p`'s body from an admitted call entry that faults, or ends
    in an exit `bad` flags (and `bad` only flags exits the postcondition
    rejects), refutes `ProcHolds`. -/
theorem not_procHolds_of_runRefutes {n hs} {bad : Exit → Bool} (hp : F p = some proc)
    (hlen : vs.length = proc.params.length) (hpre : s.pre (γ, vs))
    (hbad : ∀ e, bad e = true → ¬ s.post (γ, vs) e)
    (h : runRefutes (run n F proc.body (calleeEntry γ proc vs) hs) bad = true) :
    ¬ ProcHolds s F p := by
  unfold runRefutes at h
  split at h
  · exact not_procHolds_of_run_error hp hlen hpre ‹_›
  · exact not_procHolds_of_run_post hp hlen hpre ‹_› (hbad _ h)
  · cases h

end RefuteProc

end LHL.Interp
