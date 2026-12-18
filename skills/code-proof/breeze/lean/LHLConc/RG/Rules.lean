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
  The rely-guarantee rules, each a theorem about `Triple` proved once
  against `CStep`.  There is no inductive judgement: an RG proof applies
  these theorems, and what it is left with are their premises, ordinary
  implications over ghosts and views.

  ## The shape of a rule

  A rule for a statement that takes a step has three kinds of premise:

  - **stability** of its precondition, `Stable Rl P`, part of what a
    triple says;
  - **the step**: from every ghost and view in `P`, each expression it
    reads evaluates (a fault is never allowed), and the view it leads to
    is in the post with a ghost the proof chooses (`∃ g'`), the step
    respecting the guarantee (`Guar`: a step that keeps the shared state
    and the ghost is free, `Guar.updLocal`, `Guar.refl`; otherwise
    `Guar.of_gu`);
  - **branches** get named preconditions, not `P ∧ b`: the guard is read
    in one step and the branch starts after it, so `P ∧ b` would have to
    be stable, which it rarely is when `b` reads shared state.

  Structural rules (`seq`, the consequence rules of `RG/Triple.lean`)
  add no stability premise.

  ## The rules

  - Basic commands (`basic` leaves), one step each, as `CStep` runs
    them: `skip`, `lassign`, `gassign`, `store`, `havocL`, `havocG`,
    `assert`, `assume`, `ret`, `retv`.  Calls are `RG/Call.lean`.
  - Sequence, conditional, loop: `seq`, `ite`, `whileDo` (and the
    `_ghost` forms).  They are the only ones: sequential code is
    `c.toC`, whose `;`, `if` and `while` are `CCmd`'s.
  - Atomicity: `atomic` and `await` take the body's sequential safety
    (`LHL.Safe`, Core's, which the release's sequential logics deliver,
    e.g. `LHL.WP.sound`) into the post, the whole block one guarantee
    check (`AtomicPost`).
  - `frame` conjoins a fact about the ghost and the shared state that the
    rely and the guarantee keep.
  - `par`: `RG/Par.lean`.

  Ported from Leanified's `LeanifiedHL/Lang/Conc/RG/Rules.lean`.
-/
import LHLConc.RG.Triple

namespace LHL.Conc.RG

open LHL LHL.Conc

variable {Gh : Type} {F : ProcTable} {Γ : RGTable Gh} {Rl Gu : Act Gh}
  {P P₁ P₂ M I Q : GAssn Gh} {R : Option Int → GAssn Gh}

/-! ## Sequencing -/

/-- A thread running `r` before `C₂`, as long as `C₂` is safe from `r`'s
    fall-through post `M`, which is stable: the environment may act between
    `r`'s end and `C₂`'s start.  Stated one index at a time, for the
    loops, whose continuation is the loop itself. -/
theorem SafeN.seq {C₂ : CCmd} (hM : Stable Rl M) :
    ∀ n, (∀ g σ, M g σ → SafeN F Rl Gu Q R n (.src C₂) g σ) →
      ∀ r g σ, SafeN F Rl Gu M R n r g σ → SafeN F Rl Gu Q R n (.seq r C₂) g σ := by
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
      intro h₂ r g σ hr
      have h₂' : ∀ g σ, M g σ → SafeN F Rl Gu Q R n (.src C₂) g σ :=
        fun g σ hm => (h₂ g σ hm).succ
      refine ⟨nofun, (fun _ e => by cases e), fun res hc => ?_, fun _ g' γ' henv => ?_⟩
      · cases hc with
        | seqStep hc₀ =>
            rename_i res₀
            have hs := hr.2.2.1 res₀ hc₀
            cases res₀ with
            | next r' σ' =>
                obtain ⟨g', hg, hs⟩ := hs
                exact ⟨g', hg, ih h₂' r' g' σ' hs⟩
            | fault _ => exact hs
        | seqDone => exact ⟨g, .refl, h₂' g σ (hr.1 rfl)⟩
        | seqRet => exact ⟨g, .refl, hr.succ.ret_post⟩
      · by_cases hd : r = .src (.basic .skip)
        · subst hd
          exact ih h₂' _ g' _ (SafeN.skip (hM _ _ _ _ (hr.1 rfl) henv))
        · exact ih h₂' _ g' _ (hr.2.2.2 hd g' γ' henv)

/-- Every statement rule: a stable precondition, a term that is not
    finished, and the steps it can take from the precondition. -/
theorem Triple.of_steps {C : CCmd} (hP : Stable Rl P) (hC : C ≠ .basic .skip)
    (h : ∀ n, ValidN F Γ n → ∀ g σ, P g σ → ∀ res, CStep F (.src C) σ res →
      StepSafe Gu (SafeN F Rl Gu Q R n) g σ res) :
    Triple F Γ Rl Gu P C Q R := by
  refine ⟨hP, fun n => ?_⟩
  induction n with
  | zero =>
      intro hΓ g σ hp
      exact ⟨fun e => absurd (Rt.src.inj e) hC, (fun _ e => by cases e), h 0 hΓ g σ hp,
        fun _ _ _ _ => trivial⟩
  | succ n ih =>
      intro hΓ g σ hp
      exact ⟨fun e => absurd (Rt.src.inj e) hC, (fun _ e => by cases e), h (n + 1) hΓ g σ hp,
        fun _ g' γ' henv => ih hΓ.succ g' _ (hP _ _ _ _ hp henv)⟩

/-- **Sequence**. -/
theorem Triple.seq {C₁ C₂ : CCmd} (h₁ : Triple F Γ Rl Gu P C₁ M R)
    (h₂ : Triple F Γ Rl Gu M C₂ Q R) : Triple F Γ Rl Gu P (.seq C₁ C₂) Q R :=
  Triple.of_steps h₁.stable nofun fun n hΓ g σ hp res hc => by
    cases hc
    exact ⟨g, .refl, SafeN.seq h₂.stable n (fun _ _ hm => h₂.safe' hΓ hm) _ g σ (h₁.safe' hΓ hp)⟩

/-! ## Tests and loops -/

/-- **Conditional**.  The guard evaluates; each branch starts from its
    own stable precondition. -/
theorem Triple.ite {b : BExpr} {C₁ C₂ : CCmd} (hP : Stable Rl P)
    (hb : ∀ g σ, P g σ → ∃ bv, evalBExpr b σ = .ok bv ∧
      (bv = true → P₁ g σ) ∧ (bv = false → P₂ g σ))
    (h₁ : Triple F Γ Rl Gu P₁ C₁ Q R) (h₂ : Triple F Γ Rl Gu P₂ C₂ Q R) :
    Triple F Γ Rl Gu P (.ite b C₁ C₂) Q R :=
  Triple.of_steps hP nofun fun n hΓ g σ hp res hc => by
    obtain ⟨bv, hv, ht, hf⟩ := hb g σ hp
    cases hc with
    | ite_true hb' => rw [hv] at hb'; cases hb'; exact ⟨g, .refl, h₁.safe' hΓ (ht rfl)⟩
    | ite_false hb' => rw [hv] at hb'; cases hb'; exact ⟨g, .refl, h₂.safe' hΓ (hf rfl)⟩
    | ite_err hb' => rw [hv] at hb'; cases hb'

/-- The loop, up to `N` steps, once the body is known safe up to there:
    the induction both loop rules share. -/
theorem SafeN.loop {r₀ : Rt} (hI : Stable Rl I) (N : Nat)
    (hstep : ∀ k, k < N → ∀ g σ, I g σ →
      (∀ g σ, I g σ → SafeN F Rl Gu Q R k r₀ g σ) →
      ∀ res, CStep F r₀ σ res → StepSafe Gu (SafeN F Rl Gu Q R k) g σ res)
    (hr₀ : r₀ ≠ .src (.basic .skip)) (hr₀' : ∀ mv, r₀ ≠ .ret mv) :
    ∀ k, k ≤ N → ∀ g σ, I g σ → SafeN F Rl Gu Q R k r₀ g σ := by
  intro k
  induction k with
  | zero => intros; trivial
  | succ k ih =>
      intro hk g σ hi
      have ih' := ih (by omega)
      exact ⟨fun e => absurd e hr₀, fun mv e => absurd e (hr₀' mv),
        hstep k (by omega) g σ hi ih', fun _ g' γ' henv => ih' g' _ (hI _ _ _ _ hi henv)⟩

/-- **Loop**, with invariant `I`: the guard
    evaluates under `I`; when it is true the body runs from its own stable
    precondition `P₁` back into `I`; when it is false the loop ends in
    `Q`. -/
theorem Triple.whileDo {b : BExpr} {C : CCmd} (hI : Stable Rl I)
    (hb : ∀ g σ, I g σ → ∃ bv, evalBExpr b σ = .ok bv ∧
      (bv = true → P₁ g σ) ∧ (bv = false → Q g σ))
    (hc : Triple F Γ Rl Gu P₁ C I R) : Triple F Γ Rl Gu I (.whileDo b C) Q R := by
  refine ⟨hI, fun n hΓ g σ hi => ?_⟩
  refine SafeN.loop (r₀ := .src (.whileDo b C)) hI (n + 1) (fun k hk g σ hi ih res hc' => ?_)
    nofun (fun _ e => by cases e)
    (n + 1) (Nat.le_refl _) g σ hi
  obtain ⟨bv, hv, ht, hf⟩ := hb g σ hi
  cases hc' with
  | while_true hb' =>
      rw [hv] at hb'; cases hb'
      exact ⟨g, .refl, SafeN.seq hI k ih _ g σ ((hc.safe hΓ (ht rfl)).le (by omega))⟩
  | while_false hb' => rw [hv] at hb'; cases hb'; exact ⟨g, .refl, SafeN.skip (hf rfl)⟩
  | while_err hb' => rw [hv] at hb'; cases hb'

/-! ### A ghost move at the test

The test is a step, and a step may change the ghost alone as the
guarantee allows (`Guar` with the view unchanged): a test can record in
the ghost what it saw.  The rules above are these with the ghost kept. -/

/-- **Conditional, with a ghost move at the test.** -/
theorem Triple.ite_ghost {b : BExpr} {C₁ C₂ : CCmd} (hP : Stable Rl P)
    (hb : ∀ g σ, P g σ → ∃ bv, evalBExpr b σ = .ok bv ∧
      (bv = true → ∃ g', Guar Gu g σ g' σ ∧ P₁ g' σ) ∧
      (bv = false → ∃ g', Guar Gu g σ g' σ ∧ P₂ g' σ))
    (h₁ : Triple F Γ Rl Gu P₁ C₁ Q R) (h₂ : Triple F Γ Rl Gu P₂ C₂ Q R) :
    Triple F Γ Rl Gu P (.ite b C₁ C₂) Q R :=
  Triple.of_steps hP nofun fun n hΓ g σ hp res hc => by
    obtain ⟨bv, hv, ht, hf⟩ := hb g σ hp
    cases hc with
    | ite_true hb' =>
        rw [hv] at hb'; cases hb'
        obtain ⟨g', hg, h⟩ := ht rfl
        exact ⟨g', hg, h₁.safe' hΓ h⟩
    | ite_false hb' =>
        rw [hv] at hb'; cases hb'
        obtain ⟨g', hg, h⟩ := hf rfl
        exact ⟨g', hg, h₂.safe' hΓ h⟩
    | ite_err hb' => rw [hv] at hb'; cases hb'

/-- **Loop, with a ghost move at the test.** -/
theorem Triple.whileDo_ghost {b : BExpr} {C : CCmd} (hI : Stable Rl I)
    (hb : ∀ g σ, I g σ → ∃ bv, evalBExpr b σ = .ok bv ∧
      (bv = true → ∃ g', Guar Gu g σ g' σ ∧ P₁ g' σ) ∧
      (bv = false → ∃ g', Guar Gu g σ g' σ ∧ Q g' σ))
    (hc : Triple F Γ Rl Gu P₁ C I R) : Triple F Γ Rl Gu I (.whileDo b C) Q R := by
  refine ⟨hI, fun n hΓ g σ hi => ?_⟩
  refine SafeN.loop (r₀ := .src (.whileDo b C)) hI (n + 1) (fun k hk g σ hi ih res hc' => ?_)
    nofun (fun _ e => by cases e) (n + 1) (Nat.le_refl _) g σ hi
  obtain ⟨bv, hv, ht, hf⟩ := hb g σ hi
  cases hc' with
  | while_true hb' =>
      rw [hv] at hb'; cases hb'
      obtain ⟨g', hg, h⟩ := ht rfl
      exact ⟨g', hg, SafeN.seq hI k ih _ g' σ ((hc.safe hΓ h).le (by omega))⟩
  | while_false hb' =>
      rw [hv] at hb'; cases hb'
      obtain ⟨g', hg, h⟩ := hf rfl
      exact ⟨g', hg, SafeN.skip h⟩
  | while_err hb' => rw [hv] at hb'; cases hb'

/-! ## Basic commands -/

/-- **Skip**: falling through at once. -/
theorem Triple.skip (hP : Stable Rl P) (h : ∀ g σ, P g σ → Q g σ) :
    Triple F Γ Rl Gu P (.basic .skip) Q R :=
  ⟨hP, fun _ _ _ _ hp => SafeN.skip (h _ _ hp)⟩

/-- **Local assignment**: `e` evaluates, and the new view is in `Q`, with
    a ghost move the guarantee allows (none: `Guar.updLocal`). -/
theorem Triple.lassign {x : Var} {e : Expr} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → ∃ v, evalExpr e σ = .ok v ∧
      ∃ g', Guar Gu g σ g' (σ.updLocal x v) ∧ Q g' (σ.updLocal x v)) :
    Triple F Γ Rl Gu P (.basic (.lassign x e)) Q R :=
  Triple.of_steps hP (by simp) fun n _ g σ hp res hc => by
    obtain ⟨v, hv, g', hg, hq⟩ := h g σ hp
    cases hc with
    | lassign_ok hv' => rw [hv] at hv'; cases hv'; exact ⟨g', hg, SafeN.skip hq⟩
    | lassign_err hv' => rw [hv] at hv'; cases hv'

/-- **Global assignment**. -/
theorem Triple.gassign {gx : GVar} {e : Expr} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → ∃ v, evalExpr e σ = .ok v ∧
      ∃ g', Guar Gu g σ g' (σ.updGVar gx v) ∧ Q g' (σ.updGVar gx v)) :
    Triple F Γ Rl Gu P (.basic (.gassign gx e)) Q R :=
  Triple.of_steps hP (by simp) fun n _ g σ hp res hc => by
    obtain ⟨v, hv, g', hg, hq⟩ := h g σ hp
    cases hc with
    | gassign_ok hv' => rw [hv] at hv'; cases hv'; exact ⟨g', hg, SafeN.skip hq⟩
    | gassign_err hv' => rw [hv] at hv'; cases hv'

/-- **Array store**: index and value evaluate, the index is in bounds. -/
theorem Triple.store {ga : GAVar} {idx val : Expr} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → ∃ i v, evalExpr idx σ = .ok i ∧ evalExpr val σ = .ok v ∧
      0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length ∧
      ∃ g', Guar Gu g σ g' (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v)) ∧
        Q g' (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))) :
    Triple F Γ Rl Gu P (.basic (.store ga idx val)) Q R :=
  Triple.of_steps hP (by simp) fun n _ g σ hp res hc => by
    obtain ⟨i, v, hi, hv, h0, hl, g', hg, hq⟩ := h g σ hp
    cases hc with
    | store_ok hi' hv' =>
        rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'
        exact ⟨g', hg, SafeN.skip hq⟩
    | store_oob hi' hv' hn =>
        rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'
        exact hn ⟨h0, hl⟩
    | store_err_idx hi' => rw [hi] at hi'; cases hi'
    | store_err_val hi' hv' => rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'

/-- **Havoc** of a local: whatever value `x` gets. -/
theorem Triple.havocL {x : Var} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → ∀ v, ∃ g', Guar Gu g σ g' (σ.updLocal x v) ∧ Q g' (σ.updLocal x v)) :
    Triple F Γ Rl Gu P (.basic (.havocL x)) Q R :=
  Triple.of_steps hP (by simp) fun n _ g σ hp res hc => by
    cases hc with
    | havocL v => obtain ⟨g', hg, hq⟩ := h g σ hp v; exact ⟨g', hg, SafeN.skip hq⟩

/-- **Havoc** of a global. -/
theorem Triple.havocG {gx : GVar} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → ∀ v, ∃ g', Guar Gu g σ g' (σ.updGVar gx v) ∧ Q g' (σ.updGVar gx v)) :
    Triple F Γ Rl Gu P (.basic (.havocG gx)) Q R :=
  Triple.of_steps hP (by simp) fun n _ g σ hp res hc => by
    cases hc with
    | havocG v => obtain ⟨g', hg, hq⟩ := h g σ hp v; exact ⟨g', hg, SafeN.skip hq⟩

/-- **Assertion**: the guard evaluates to `true`. -/
theorem Triple.assert {b : BExpr} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → evalBExpr b σ = .ok true ∧ Q g σ) :
    Triple F Γ Rl Gu P (.basic (.assert b)) Q R :=
  Triple.of_steps hP (by simp) fun n _ g σ hp res hc => by
    obtain ⟨hv, hq⟩ := h g σ hp
    cases hc with
    | assert_ok _ => exact ⟨g, .refl, SafeN.skip hq⟩
    | assert_false hb => rw [hv] at hb; cases hb
    | assert_err hb => rw [hv] at hb; cases hb

/-- **Assumption**: the guard evaluates; when it is false the thread is
    blocked and owes nothing. -/
theorem Triple.assume {b : BExpr} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → ∃ bv, evalBExpr b σ = .ok bv ∧ (bv = true → Q g σ)) :
    Triple F Γ Rl Gu P (.basic (.assume b)) Q R :=
  Triple.of_steps hP (by simp) fun n _ g σ hp res hc => by
    obtain ⟨bv, hv, hq⟩ := h g σ hp
    cases hc with
    | assume_ok hb => rw [hv] at hb; cases hb; exact ⟨g, .refl, SafeN.skip (hq rfl)⟩
    | assume_err hb => rw [hv] at hb; cases hb

/-! ### A ghost move at an assertion or an assumption

As at a test (`ite_ghost`), the step changes nothing but may move the
ghost as the guarantee allows.  `assert` and `assume` are these with the
ghost kept. -/

/-- **Assertion, with a ghost move.** -/
theorem Triple.assert_ghost {b : BExpr} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → evalBExpr b σ = .ok true ∧ ∃ g', Guar Gu g σ g' σ ∧ Q g' σ) :
    Triple F Γ Rl Gu P (.basic (.assert b)) Q R :=
  Triple.of_steps hP (by simp) fun n _ g σ hp res hc => by
    obtain ⟨hv, g', hg, hq⟩ := h g σ hp
    cases hc with
    | assert_ok _ => exact ⟨g', hg, SafeN.skip hq⟩
    | assert_false hb => rw [hv] at hb; cases hb
    | assert_err hb => rw [hv] at hb; cases hb

/-- **Assumption, with a ghost move.** -/
theorem Triple.assume_ghost {b : BExpr} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → ∃ bv, evalBExpr b σ = .ok bv ∧
      (bv = true → ∃ g', Guar Gu g σ g' σ ∧ Q g' σ)) :
    Triple F Γ Rl Gu P (.basic (.assume b)) Q R :=
  Triple.of_steps hP (by simp) fun n _ g σ hp res hc => by
    obtain ⟨bv, hv, hq⟩ := h g σ hp
    cases hc with
    | assume_ok hb =>
        rw [hv] at hb; cases hb
        obtain ⟨g', hg, h⟩ := hq rfl
        exact ⟨g', hg, SafeN.skip h⟩
    | assume_err hb => rw [hv] at hb; cases hb

/-- **Return** without a value, into `R none`, which must be stable: the
    returned thread waits for its call frame or its end. -/
theorem Triple.ret (hP : Stable Rl P) (hR : Stable Rl (R none))
    (h : ∀ g σ, P g σ → R none g σ) : Triple F Γ Rl Gu P (.basic .ret) Q R :=
  Triple.of_steps hP (by simp) fun n _ g σ hp res hc => by
    cases hc
    exact ⟨g, .refl, SafeN.ret hR (h g σ hp)⟩

/-- **Return** with a value. -/
theorem Triple.retv {e : Expr} (hP : Stable Rl P) (hR : ∀ v, Stable Rl (R (some v)))
    (h : ∀ g σ, P g σ → ∃ v, evalExpr e σ = .ok v ∧ R (some v) g σ) :
    Triple F Γ Rl Gu P (.basic (.retv e)) Q R :=
  Triple.of_steps hP (by simp) fun n _ g σ hp res hc => by
    obtain ⟨v, hv, hr⟩ := h g σ hp
    cases hc with
    | retv_ok hv' => rw [hv] at hv'; cases hv'; exact ⟨g, .refl, SafeN.ret (hR v) hr⟩
    | retv_err hv' => rw [hv] at hv'; cases hv'

/-! ## Atomic blocks and `await` -/

/-- Whether a sequential command can leave by `ret` or `retv` (a call
    inside it cannot: the callee's return ends at the call). -/
def _root_.LHL.Cmd.mayRet : Cmd → Bool
  | .ret | .retv _ => true
  | .seq c₁ c₂ | .ite _ c₁ c₂ => c₁.mayRet || c₂.mayRet
  | .whileDo _ c => c.mayRet
  | _ => false

theorem _root_.LHL.BigStep.mayRet {c : Cmd} {σ : State} {mv : Option Int} {τ : State}
    (h : BigStep F c σ (.ok (.ret mv τ))) : c.mayRet = true := by
  generalize ho : (Except.ok (Exit.ret mv τ) : Except Fault Exit) = o at h
  induction h with
  | ret | retv_ok => rfl
  | seq_ret _ ih => simp [Cmd.mayRet, ih ho]
  | seq_ok _ _ _ ih₂ => simp [Cmd.mayRet, ih₂ ho]
  | ite_true _ _ ih => simp [Cmd.mayRet, ih ho]
  | ite_false _ _ ih => simp [Cmd.mayRet, ih ho]
  | while_true_ok _ _ _ _ ih₂ => exact ih₂ ho
  | while_true_ret _ _ ih => simp [Cmd.mayRet, ih ho]
  | _ => cases ho

/-- What an atomic block's outcome owes, from ghost `g` and view `σ`:
    fallen off its end into `Q`, returned into `R`, each with a ghost move
    the guarantee allows (the whole block is one step). -/
def ExitPost (Gu : Act Gh) (Q : GAssn Gh) (R : Option Int → GAssn Gh) (g : Gh) (σ : State) :
    Exit → Prop
  | .ok τ => ∃ g', Guar Gu g σ g' τ ∧ Q g' τ
  | .ret mv τ => ∃ g', Guar Gu g σ g' τ ∧ R mv g' τ

/-- What an atomic body owes: Core's sequential safety, into
    `ExitPost`.  The release's sequential logics prove it
    (`LHL.WP.sound`, `LHL.Hoare`), or a direct inversion of `BigStep`. -/
def AtomicPost (F : ProcTable) (Gu : Act Gh) (c : Cmd) (Q : GAssn Gh)
    (R : Option Int → GAssn Gh) (g : Gh) (σ : State) : Prop :=
  LHL.Safe F c σ (ExitPost Gu Q R g σ)

/-- One atomic step. -/
theorem AtomicPost.stepSafe {c : Cmd} (hR : c.mayRet = true → ∀ mv, Stable Rl (R mv))
    {n : Nat} {g : Gh} {σ : State} (h : AtomicPost F Gu c Q R g σ) {o : Except Fault Exit}
    (ho : BigStep F c σ o) :
    StepSafe Gu (SafeN F Rl Gu Q R n) g σ (StepRes.ofBigStep o) := by
  obtain ⟨e, rfl, he⟩ := h o ho
  cases e with
  | ok τ => obtain ⟨g', hg, hq⟩ := he; exact ⟨g', hg, SafeN.skip hq⟩
  | ret mv τ =>
      obtain ⟨g', hg, hr⟩ := he
      exact ⟨g', hg, SafeN.ret (hR ho.mayRet mv) hr⟩

/-- An atomic post from a weaker one's pieces. -/
theorem AtomicPost.mono {c : Cmd} {g : Gh} {σ : State} {Φ : Exit → Prop}
    (h : LHL.Safe F c σ Φ) (hΦ : ∀ e, Φ e → ExitPost Gu Q R g σ e) :
    AtomicPost F Gu c Q R g σ := by
  intro o ho
  obtain ⟨e, rfl, he⟩ := h o ho
  exact ⟨e, rfl, hΦ e he⟩

/-- `skip` as an atomic body. -/
theorem AtomicPost.skip {g g' : Gh} {σ : State} (hg : Guar Gu g σ g' σ) (hq : Q g' σ) :
    AtomicPost F Gu .skip Q R g σ := by
  intro o ho; cases ho; exact ⟨_, rfl, g', hg, hq⟩

/-- A local assignment as an atomic body. -/
theorem AtomicPost.lassign {x : Var} {e : Expr} {v : Int} {g g' : Gh} {σ : State}
    (hv : evalExpr e σ = .ok v) (hg : Guar Gu g σ g' (σ.updLocal x v))
    (hq : Q g' (σ.updLocal x v)) : AtomicPost F Gu (.lassign x e) Q R g σ := by
  intro o ho
  cases ho with
  | lassign_ok h => rw [hv] at h; cases h; exact ⟨_, rfl, g', hg, hq⟩
  | lassign_err h => rw [hv] at h; cases h

/-- A global assignment as an atomic body. -/
theorem AtomicPost.gassign {gx : GVar} {e : Expr} {v : Int} {g g' : Gh} {σ : State}
    (hv : evalExpr e σ = .ok v) (hg : Guar Gu g σ g' (σ.updGVar gx v))
    (hq : Q g' (σ.updGVar gx v)) : AtomicPost F Gu (.gassign gx e) Q R g σ := by
  intro o ho
  cases ho with
  | gassign_ok h => rw [hv] at h; cases h; exact ⟨_, rfl, g', hg, hq⟩
  | gassign_err h => rw [hv] at h; cases h

/-- A store, in bounds, as an atomic body. -/
theorem AtomicPost.store {ga : GAVar} {idx val : Expr} {i v : Int} {g g' : Gh} {σ : State}
    (hi : evalExpr idx σ = .ok i) (hv : evalExpr val σ = .ok v) (h0 : 0 ≤ i)
    (hl : i.toNat < (σ.glob.arrs ga).length)
    (hg : Guar Gu g σ g' (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v)))
    (hq : Q g' (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))) :
    AtomicPost F Gu (.store ga idx val) Q R g σ := by
  intro o ho
  cases ho with
  | store_ok hi' hv' =>
      rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'; exact ⟨_, rfl, g', hg, hq⟩
  | store_oob hi' hv' hn =>
      rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'; exact (hn ⟨h0, hl⟩).elim
  | store_err_idx hi' => rw [hi] at hi'; cases hi'
  | store_err_val hi' hv' => rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'

/-- A sequence as an atomic body: the first part into a middle
    assertion on Core's exits (`LHL.WP.onOk`-style: a return of the first
    part is the block's return), the second from it. -/
theorem AtomicPost.seq {c₁ c₂ : Cmd} {g : Gh} {σ : State} {M : State → Prop}
    (h₁ : LHL.Safe F c₁ σ (fun e => match e with
      | .ok τ => M τ
      | .ret mv τ => ExitPost Gu Q R g σ (.ret mv τ)))
    (h₂ : ∀ τ, M τ → LHL.Safe F c₂ τ (ExitPost Gu Q R g σ)) :
    AtomicPost F Gu (.seq c₁ c₂) Q R g σ := by
  intro o ho
  cases ho with
  | seq_err h => obtain ⟨_, he, _⟩ := h₁ _ h; cases he
  | seq_ret h => obtain ⟨_, he, hm⟩ := h₁ _ h; cases he; exact ⟨_, rfl, hm⟩
  | seq_ok h h' => obtain ⟨_, he, hm⟩ := h₁ _ h; cases he; exact h₂ _ hm _ h'

/-- A conditional as an atomic body, its guard evaluated first. -/
theorem AtomicPost.ite {b : BExpr} {c₁ c₂ : Cmd} {g : Gh} {σ : State} {bv : Bool}
    (hb : evalBExpr b σ = .ok bv) (h₁ : bv = true → AtomicPost F Gu c₁ Q R g σ)
    (h₂ : bv = false → AtomicPost F Gu c₂ Q R g σ) :
    AtomicPost F Gu (.ite b c₁ c₂) Q R g σ := by
  intro o ho
  cases ho with
  | ite_err h => rw [hb] at h; cases h
  | ite_true h hc => rw [hb] at h; cases h; exact h₁ rfl _ hc
  | ite_false h hc => rw [hb] at h; cases h; exact h₂ rfl _ hc

/-- **Atomic block** `⟨c⟩`: the body's sequential safety into the posts,
    one guarantee check for the whole block.  A body that may return needs
    its return post stable. -/
theorem Triple.atomic {c : Cmd} (hP : Stable Rl P)
    (hR : c.mayRet = true → ∀ mv, Stable Rl (R mv))
    (h : ∀ g σ, P g σ → AtomicPost F Gu c Q R g σ) :
    Triple F Γ Rl Gu P (.atomic c) Q R :=
  Triple.of_steps hP nofun fun n _ g σ hp res hc => by
    cases hc with
    | atomic ho => exact (h g σ hp).stepSafe hR ho

/-- **Await** `⟨await b then c⟩`: the guard evaluates, and when it is
    true the body runs as an atomic block.  While it is false the thread
    is blocked and owes nothing. -/
theorem Triple.await {b : BExpr} {c : Cmd} (hP : Stable Rl P)
    (hR : c.mayRet = true → ∀ mv, Stable Rl (R mv))
    (h : ∀ g σ, P g σ → ∃ bv, evalBExpr b σ = .ok bv ∧ (bv = true → AtomicPost F Gu c Q R g σ)) :
    Triple F Γ Rl Gu P (.await b c) Q R :=
  Triple.of_steps hP nofun fun n _ g σ hp res hc => by
    obtain ⟨bv, hv, ht⟩ := h g σ hp
    cases hc with
    | await hb ho => rw [hv] at hb; cases hb; exact (ht rfl).stepSafe hR ho
    | await_err hb => rw [hv] at hb; cases hb

/-! ## Frame -/

/-- **Frame**: a fact `Fr` about the ghost and the shared state that the
    rely and the guarantee keep holds throughout, so it can be left out of
    a derivation and conjoined afterwards.  Steps that keep the shared
    state and the ghost keep it, as it reads nothing else. -/
theorem Triple.frame {C : CCmd} {Fr : Gh → GlobalState → Prop}
    (h : Triple F Γ Rl Gu P C Q R) (hRl : Rl ≤ Act.preserves Fr) (hGu : Gu ≤ Act.preserves Fr) :
    Triple F Γ Rl Gu (fun g σ => P g σ ∧ Fr g σ.glob) C (fun g σ => Q g σ ∧ Fr g σ.glob)
      (fun mv g σ => R mv g σ ∧ Fr g σ.glob) := by
  have hguar : ∀ {g σ g' σ'}, Fr g σ.glob → Guar Gu g σ g' σ' → Fr g' σ'.glob := by
    intro g σ g' σ' hf hg
    rcases hg with ⟨rfl, he⟩ | hu
    · rw [he]; exact hf
    · exact hGu _ _ _ _ hu hf
  have key : ∀ n r g σ, SafeN F Rl Gu Q R n r g σ → Fr g σ.glob →
      SafeN F Rl Gu (fun g σ => Q g σ ∧ Fr g σ.glob) (fun mv g σ => R mv g σ ∧ Fr g σ.glob)
        n r g σ := by
    intro n
    induction n with
    | zero => intros; trivial
    | succ n ih =>
        intro r g σ hs hf
        obtain ⟨hq, hr, hst, he⟩ := hs
        refine ⟨fun e => ⟨hq e, hf⟩, fun mv e => ⟨hr mv e, hf⟩, fun res hc => ?_,
          fun hne g' γ' henv => ih _ _ _ (he hne g' γ' henv) (hRl _ _ _ _ henv hf)⟩
        have := hst res hc
        cases res with
        | next r' σ' =>
            obtain ⟨g', hg, hs'⟩ := this
            exact ⟨g', hg, ih _ _ _ hs' (hguar hf hg)⟩
        | fault _ => exact this
  exact ⟨h.stable.and fun _ _ _ _ hf hr => hRl _ _ _ _ hr hf,
    fun n hΓ g σ ⟨hp, hf⟩ => key _ _ g σ (h.safe hΓ hp) hf⟩

end LHL.Conc.RG
