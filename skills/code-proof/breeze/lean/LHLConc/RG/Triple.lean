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
  The meaning of a rely-guarantee triple, on the interleaving semantics,
  and the theorem that concludes every RG proof of a program.

  ## The triple

  `Triple F Γ Rl Gu P C Q R` says that a thread starting `C` from a ghost
  and view in `P`, alongside an environment whose steps `Rl` allows, is
  *safe*: for as many steps as one counts, its own and the environment's
  interleaved,

  - it never faults;
  - each of its own steps respects the guarantee `Gu` (`Guar`: it changes
    neither the shared state nor the ghost, or it changes them as `Gu`
    allows), with a ghost value the proof chooses for after the step;
  - when it falls through (`src (basic skip)`) its ghost and view are in `Q`
    at that moment; when it returns (`ret mv`) they are in `R mv`, and stay
    there while the environment acts, until the enclosing call or the
    thread ends;
  - a blocked thread and a divergent one owe nothing (partial correctness).

  `P` is stable under `Rl` (part of the definition): the environment may
  act before the first step.  A fall-through post is checked when reached:
  whatever runs next asks for it as its own stable precondition, and a
  context that waits on a finished thread (a `par` node, a call frame)
  asks for its stability.  So each assertion of a derivation is checked
  for stability once, as the precondition it is.

  `SafeN … n r g σ` is the step-indexed form, by recursion on `n`: true at
  `0`; at `n + 1`, the post if `r` is finished, every step's result
  (`StepSafe`), and every environment step, each leaving `SafeN n`.

  ## Procedures and recursion

  Procedures are the release's sequential `Proc`s, whose bodies run
  statement by statement inside the calling thread, as `proc.body.toC`.
  A triple is relative to a *contract table* `Γ : RGTable Gh`: for each
  procedure name, the set of body specifications (`BodySpec`: a rely, a
  guarantee, a precondition on the callee's entry view, a postcondition
  per returned value) that calls may use.  `ValidN F Γ n` says that every body meets every one of
  its specifications for `n` steps; a triple assumes it for `n` and gives
  `n + 1`.  Entering a call is a step, so a call is safe for `n + 1` steps
  as soon as the body is safe for `n`: that is what lets a body's proof
  assume its own contract (`RG/Call.lean`).  `Valid F Γ` (each body
  derives each of its specifications as a triple, relative to `Γ`) gives
  `ValidN F Γ n` for every `n`, by induction (`Valid.validN`).  A
  derivation without calls takes the empty table (`RGTable.empty`).

  ## The closed-system theorem

  `Triple.cholds`: a triple for `main`, from every entry state the
  specification admits, with the specification's postcondition as
  fall-through and return post, under a valid table, gives `CHolds`.

  Ported from Leanified's `LeanifiedHL/Lang/Conc/RG/Triple.lean` (design,
  not text); the table and the index carried by `ValidN` are new.
-/
import LHLConc.RG.Assn

namespace LHL.Conc.RG

open LHL LHL.Conc

variable {Gh : Type}

/-! ## Own steps -/

/-- An own step from ghost `g` and view `σ` to `g'` and `σ'` respects the
    guarantee `Gu`: it changes neither the ghost nor the shared state (a
    step on locals, a guard, a call's entry or exit, a fork or a join), or
    its change of them is one `Gu` allows. -/
def Guar (Gu : Act Gh) (g : Gh) (σ : State) (g' : Gh) (σ' : State) : Prop :=
  (g' = g ∧ σ'.glob = σ.glob) ∨ Gu g σ.glob g' σ'.glob

namespace Guar

variable {Gu Gu' : Act Gh} {g g' : Gh} {σ σ' : State}

theorem of_gu (h : Gu g σ.glob g' σ'.glob) : Guar Gu g σ g' σ' := .inr h

/-- A step that keeps the ghost and the shared state needs no guarantee. -/
theorem invisible (h : σ'.glob = σ.glob) : Guar Gu g σ g σ' := .inl ⟨rfl, h⟩

theorem refl : Guar Gu g σ g σ := invisible rfl

/-- A write to a local, keeping the ghost, needs no guarantee. -/
theorem updLocal {x : Var} {v : Int} : Guar Gu g σ g (σ.updLocal x v) := invisible rfl

theorem mono (h : Gu ≤ Gu') (hg : Guar Gu g σ g' σ') : Guar Gu' g σ g' σ' :=
  hg.imp id (h _ _ _ _)

/-- A guarantee step seen on a view with the same shared state. -/
theorem withGlob {ℓ ℓ' : Var → Int} (hg : Guar Gu g σ g' σ') :
    Guar Gu g { glob := σ.glob, loc := ℓ } g' { glob := σ'.glob, loc := ℓ' } := hg

end Guar

/-! ## Step-indexed safety -/

/-- What one step's result owes, the term it leads to having to satisfy
    `S`: a fault never happens; a step that goes on respects the
    guarantee, with some next ghost `g'` from which the new term satisfies
    `S`. -/
def StepSafe (Gu : Act Gh) (S : Rt → Gh → State → Prop) (g : Gh) (σ : State) :
    StepRes → Prop
  | .next r' σ' => ∃ g', Guar Gu g σ g' σ' ∧ S r' g' σ'
  | .fault _ => False

/-- `SafeN F Rl Gu Q R n r g σ`: the thread `r`, with ghost `g` and view
    `σ`, is safe for `n` more steps, its own or the environment's.
    Fallen through, it meets `Q`; returned with `mv`, it meets `R mv`;
    every step it can take meets `StepSafe`; every environment step leaves
    it safe, except once it has fallen through, when what follows is the
    context's business. -/
def SafeN (F : ProcTable) (Rl Gu : Act Gh) (Q : GAssn Gh) (R : Option Int → GAssn Gh) :
    Nat → Rt → Gh → State → Prop
  | 0, _, _, _ => True
  | n + 1, r, g, σ =>
      (r = .src (.basic .skip) → Q g σ) ∧
      (∀ mv, r = .ret mv → R mv g σ) ∧
      (∀ res, CStep F r σ res → StepSafe Gu (SafeN F Rl Gu Q R n) g σ res) ∧
      (r ≠ .src (.basic .skip) → ∀ g' γ', Rl g σ.glob g' γ' →
        SafeN F Rl Gu Q R n r g' (σ.withGlob γ'))

/-! ## Contract tables -/

/-- A specification of a procedure body, for the calls that use it: the
    rely and guarantee the body runs under, a precondition on the callee's
    entry view (the caller's shared state, the parameters bound as
    locals), and a postcondition for each way of leaving (`none`: fallen
    off the end or `ret`; `some v`: `retv` with value `v`). -/
structure BodySpec (Gh : Type) where
  rely : Act Gh
  guar : Act Gh
  pre : GAssn Gh
  post : Option Int → GAssn Gh

/-- A contract table: the body specifications each procedure may be called
    with.  A family, so a specification may depend on the arguments, on
    logical variables, on the calling thread. -/
abbrev RGTable (Gh : Type) := PName → BodySpec Gh → Prop

/-- The table that allows no call. -/
def RGTable.empty : RGTable Gh := fun _ _ => False

/-- Every body meets every specification the table gives it, for `n`
    steps, its posts stable under its rely. -/
def ValidN (F : ProcTable) (Γ : RGTable Gh) (n : Nat) : Prop :=
  ∀ p S, Γ p S → ∃ proc, F p = some proc ∧ (∀ mv, Stable S.rely (S.post mv)) ∧
    ∀ g σ, S.pre g σ → SafeN F S.rely S.guar (S.post none) S.post n (.src proc.body.toC) g σ

/-! ## The triple -/

/-- **The rely-guarantee triple.**  `Γ; Rl, Gu ⊢ {P} C {Q | R}`: `P` is
    stable under the rely, and from every ghost and view in `P`, `C` is
    safe for `n + 1` steps whenever the table's bodies are for `n`. -/
def Triple (F : ProcTable) (Γ : RGTable Gh) (Rl Gu : Act Gh) (P : GAssn Gh) (C : CCmd)
    (Q : GAssn Gh) (R : Option Int → GAssn Gh) : Prop :=
  Stable Rl P ∧ ∀ n, ValidN F Γ n → ∀ g σ, P g σ → SafeN F Rl Gu Q R (n + 1) (.src C) g σ

/-- A valid table: each body derives each of its specifications, relative
    to the table itself (so recursion is allowed), its posts stable. -/
def Valid (F : ProcTable) (Γ : RGTable Gh) : Prop :=
  ∀ p S, Γ p S → ∃ proc, F p = some proc ∧ (∀ mv, Stable S.rely (S.post mv)) ∧
    Triple F Γ S.rely S.guar S.pre proc.body.toC (S.post none) S.post

variable {F : ProcTable} {Γ : RGTable Gh} {Rl Rl' Gu Gu' : Act Gh}
  {P P' Q Q' : GAssn Gh} {R R' : Option Int → GAssn Gh}

@[simp] theorem SafeN_zero {r : Rt} {g : Gh} {σ : State} : SafeN F Rl Gu Q R 0 r g σ := trivial

theorem SafeN_succ {n : Nat} {r : Rt} {g : Gh} {σ : State} :
    SafeN F Rl Gu Q R (n + 1) r g σ ↔
      (r = .src (.basic .skip) → Q g σ) ∧
      (∀ mv, r = .ret mv → R mv g σ) ∧
      (∀ res, CStep F r σ res → StepSafe Gu (SafeN F Rl Gu Q R n) g σ res) ∧
      (r ≠ .src (.basic .skip) → ∀ g' γ', Rl g σ.glob g' γ' →
        SafeN F Rl Gu Q R n r g' (σ.withGlob γ')) :=
  Iff.rfl

theorem StepSafe.mono {S S' : Rt → Gh → State → Prop} (h : ∀ r g σ, S r g σ → S' r g σ)
    {g : Gh} {σ : State} {res : StepRes} (hs : StepSafe Gu S g σ res) : StepSafe Gu S' g σ res := by
  cases res with
  | next r' σ' => obtain ⟨g', hg, hs⟩ := hs; exact ⟨g', hg, h _ _ _ hs⟩
  | fault _ => exact hs

namespace SafeN

/-- Safe for one more step is safe. -/
theorem succ {n : Nat} {r : Rt} {g : Gh} {σ : State}
    (h : SafeN F Rl Gu Q R (n + 1) r g σ) : SafeN F Rl Gu Q R n r g σ := by
  induction n generalizing r g σ with
  | zero => trivial
  | succ n ih =>
      obtain ⟨hq, hr, hs, he⟩ := h
      exact ⟨hq, hr, fun res hc => (hs res hc).mono fun _ _ _ => ih,
        fun hne g' γ' henv => ih (he hne g' γ' henv)⟩

theorem le {m n : Nat} (hmn : m ≤ n) {r : Rt} {g : Gh} {σ : State}
    (h : SafeN F Rl Gu Q R n r g σ) : SafeN F Rl Gu Q R m r g σ := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.succ

/-- Weaker posts, a smaller rely, a larger guarantee. -/
theorem weaken (hQ : ∀ g σ, Q g σ → Q' g σ) (hR : ∀ mv g σ, R mv g σ → R' mv g σ)
    (hRl : Rl' ≤ Rl) (hGu : Gu ≤ Gu') {n : Nat} {r : Rt} {g : Gh} {σ : State}
    (h : SafeN F Rl Gu Q R n r g σ) : SafeN F Rl' Gu' Q' R' n r g σ := by
  induction n generalizing r g σ with
  | zero => trivial
  | succ n ih =>
      obtain ⟨hq, hr, hs, he⟩ := h
      refine ⟨fun h => hQ _ _ (hq h), fun mv h => hR _ _ _ (hr mv h), fun res hc => ?_,
        fun hne g' γ' henv => ih (he hne g' γ' (hRl _ _ _ _ henv))⟩
      have := hs res hc
      cases res with
      | next r' σ' => obtain ⟨g', hg, hs⟩ := this; exact ⟨g', hg.mono hGu, ih hs⟩
      | fault _ => exact this

/-- At a finished term, safe means the post. -/
theorem skip {n : Nat} {g : Gh} {σ : State} (h : Q g σ) :
    SafeN F Rl Gu Q R n (.src (.basic .skip)) g σ := by
  cases n with
  | zero => trivial
  | succ n => exact ⟨fun _ => h, fun _ e => (by cases e), fun res hc => (by cases hc),
      fun hne => absurd rfl hne⟩

/-- A return, into a return post the environment cannot falsify. -/
theorem ret {mv : Option Int} (hR : Stable Rl (R mv)) {n : Nat} {g : Gh} {σ : State}
    (h : R mv g σ) : SafeN F Rl Gu Q R n (.ret mv) g σ := by
  induction n generalizing g σ with
  | zero => trivial
  | succ n ih =>
      refine ⟨nofun, fun mv' e => (by cases e; exact h), fun res hc => (by cases hc),
        fun _ g' γ' henv => ih (hR _ _ _ _ h henv)⟩

/-- A returned thread does not depend on the fall-through post. -/
theorem ret_post {mv : Option Int} {n : Nat} {g : Gh} {σ : State}
    (h : SafeN F Rl Gu Q R n (.ret mv) g σ) : SafeN F Rl Gu Q' R n (.ret mv) g σ := by
  induction n generalizing g σ with
  | zero => trivial
  | succ n ih =>
      obtain ⟨_, hr, _, he⟩ := h
      exact ⟨nofun, hr, fun res hc => (by cases hc),
        fun hne g' γ' henv => ih (he hne g' γ' henv)⟩

/-- With a stable fall-through post, every environment step keeps a
    thread safe, finished or not. -/
theorem env (hQ : Stable Rl Q) {n : Nat} {r : Rt} {g g' : Gh} {σ : State} {γ' : GlobalState}
    (h : SafeN F Rl Gu Q R (n + 1) r g σ) (henv : Rl g σ.glob g' γ') :
    SafeN F Rl Gu Q R n r g' (σ.withGlob γ') := by
  by_cases hr : r = .src (.basic .skip)
  · subst hr
    exact skip (hQ _ _ _ _ (h.1 rfl) henv)
  · exact h.2.2.2 hr g' γ' henv

/-- A finished thread meets one of its posts. -/
theorem done {n : Nat} {r : Rt} {g : Gh} {σ : State}
    (h : SafeN F Rl Gu Q R (n + 1) r g σ) (hd : r.isDone = true) :
    Q g σ ∨ ∃ mv, R mv g σ := by
  rcases Rt.isDone_iff.1 hd with rfl | ⟨mv, rfl⟩
  · exact .inl (h.1 rfl)
  · exact .inr ⟨mv, h.2.1 mv rfl⟩

end SafeN

/-! ## Tables -/

theorem ValidN.succ {n : Nat} (h : ValidN F Γ (n + 1)) : ValidN F Γ n := by
  intro p S hS
  obtain ⟨proc, hp, hst, hb⟩ := h p S hS
  exact ⟨proc, hp, hst, fun g σ hpre => (hb g σ hpre).succ⟩

theorem ValidN.le {m n : Nat} (hmn : m ≤ n) (h : ValidN F Γ n) : ValidN F Γ m := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.succ

/-- **A valid table holds for every number of steps**: a body's proof
    assumes the table for `n` steps and gives `n + 1`. -/
theorem Valid.validN (hΓ : Valid F Γ) : ∀ n, ValidN F Γ n := by
  intro n
  induction n with
  | zero =>
      intro p S hS
      obtain ⟨proc, hp, hst, _⟩ := hΓ p S hS
      exact ⟨proc, hp, hst, fun _ _ _ => trivial⟩
  | succ n ih =>
      intro p S hS
      obtain ⟨proc, hp, hst, hb⟩ := hΓ p S hS
      exact ⟨proc, hp, hst, fun g σ hpre => hb.2 n ih g σ hpre⟩

theorem Valid.empty : Valid F (RGTable.empty : RGTable Gh) := fun _ _ h => h.elim

theorem ValidN.empty {n : Nat} : ValidN F (RGTable.empty : RGTable Gh) n := fun _ _ h => h.elim

/-! ## Triples -/

namespace Triple

variable {C : CCmd}

theorem stable (h : Triple F Γ Rl Gu P C Q R) : Stable Rl P := h.1

theorem safe (h : Triple F Γ Rl Gu P C Q R) {n : Nat} (hΓ : ValidN F Γ n) {g : Gh} {σ : State}
    (hP : P g σ) : SafeN F Rl Gu Q R (n + 1) (.src C) g σ :=
  h.2 n hΓ g σ hP

/-- Safe for `n` steps, from the table for `n` steps. -/
theorem safe' (h : Triple F Γ Rl Gu P C Q R) {n : Nat} (hΓ : ValidN F Γ n) {g : Gh} {σ : State}
    (hP : P g σ) : SafeN F Rl Gu Q R n (.src C) g σ :=
  (h.safe hΓ hP).succ

/-- **Consequence**: a stronger, still stable, precondition; weaker posts;
    a smaller rely; a larger guarantee. -/
theorem conseq (h : Triple F Γ Rl' Gu' P' C Q' R') (hP : Stable Rl P)
    (hPP : ∀ g σ, P g σ → P' g σ) (hQ : ∀ g σ, Q' g σ → Q g σ)
    (hR : ∀ mv g σ, R' mv g σ → R mv g σ) (hRl : Rl ≤ Rl') (hGu : Gu' ≤ Gu) :
    Triple F Γ Rl Gu P C Q R :=
  ⟨hP, fun _ hΓ _ _ hp => (h.safe hΓ (hPP _ _ hp)).weaken hQ hR hRl hGu⟩

/-- Weaker posts. -/
theorem post (h : Triple F Γ Rl Gu P C Q' R') (hQ : ∀ g σ, Q' g σ → Q g σ)
    (hR : ∀ mv g σ, R' mv g σ → R mv g σ) : Triple F Γ Rl Gu P C Q R :=
  h.conseq h.stable (fun _ _ hp => hp) hQ hR (Act.le_refl _) (Act.le_refl _)

/-- A stronger, still stable, precondition. -/
theorem pre (h : Triple F Γ Rl Gu P' C Q R) (hP : Stable Rl P)
    (hPP : ∀ g σ, P g σ → P' g σ) : Triple F Γ Rl Gu P C Q R :=
  h.conseq hP hPP (fun _ _ h => h) (fun _ _ _ h => h) (Act.le_refl _) (Act.le_refl _)

/-- A smaller rely. -/
theorem rely (h : Triple F Γ Rl' Gu P C Q R) (hRl : Rl ≤ Rl') : Triple F Γ Rl Gu P C Q R :=
  h.conseq (h.stable.mono hRl) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ h => h) hRl
    (Act.le_refl _)

/-- A larger guarantee. -/
theorem guar (h : Triple F Γ Rl Gu' P C Q R) (hGu : Gu' ≤ Gu) : Triple F Γ Rl Gu P C Q R :=
  h.conseq h.stable (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ h => h) (Act.le_refl _) hGu

/-- A precondition that is a disjunction, case by case (for instance a
    logical variable named: `∃ A, P A`). -/
theorem exists_pre {α : Sort _} {P : α → GAssn Gh} (h : ∀ a, Triple F Γ Rl Gu (P a) C Q R) :
    Triple F Γ Rl Gu (fun g σ => ∃ a, P a g σ) C Q R :=
  ⟨Stable.exists fun a => (h a).stable, fun _ hΓ _ _ ⟨a, ha⟩ => (h a).safe hΓ ha⟩

/-- An unsatisfiable precondition proves anything. -/
theorem false_pre : Triple F Γ Rl Gu (fun _ _ => False) C Q R :=
  ⟨Stable.const _, fun _ _ _ _ h => h.elim⟩

/-- A triple under a smaller table holds under a larger one. -/
theorem table {Γ' : RGTable Gh} (h : Triple F Γ Rl Gu P C Q R)
    (hsub : ∀ p S, Γ p S → Γ' p S) : Triple F Γ' Rl Gu P C Q R :=
  ⟨h.stable, fun _ hΓ' _ _ hp => h.safe (fun p S hS => hΓ' p S (hsub p S hS)) hp⟩

/-- Under a valid table, a triple is safe for every number of steps. -/
theorem safe_of_valid (h : Triple F Γ Rl Gu P C Q R) (hΓ : Valid F Γ) {n : Nat} {g : Gh}
    {σ : State} (hP : P g σ) : SafeN F Rl Gu Q R n (.src C) g σ :=
  h.safe' (hΓ.validN n) hP

end Triple

/-! ## The closed-system theorem -/

/-- Safe for every number of steps (with some ghost for each) is `CSafe`:
    no execution faults, and every one that ends meets a post. -/
theorem csafe_of_safeN {r : Rt} {σ : State} {Φ : State → Prop}
    (h : ∀ n, ∃ g, SafeN F Rl Gu Q R (n + 1) r g σ)
    (hQ : ∀ g σ, Q g σ → Φ σ) (hR : ∀ mv g σ, R mv g σ → Φ σ) : CSafe F r σ Φ := by
  intro o ho
  induction ho with
  | done hd =>
      obtain ⟨g, hg⟩ := h 0
      refine ⟨_, rfl, ?_⟩
      rcases hg.done hd with hq | ⟨mv, hr⟩
      · exact hQ _ _ hq
      · exact hR _ _ _ hr
  | step hs _ ih =>
      refine ih fun n => ?_
      obtain ⟨g, hg⟩ := h (n + 1)
      obtain ⟨g', -, h'⟩ := hg.2.2.1 _ hs
      exact ⟨g', h'⟩
  | fault hf =>
      obtain ⟨g, hg⟩ := h 0
      exact (hg.2.2.1 _ hf).elim

/-- **Closed systems.**  Under a valid contract table, a triple for `main`
    (under any rely and guarantee: a whole program has no environment),
    from a precondition `Pm σ₀` that some ghost satisfies at every entry
    state `σ₀` the specification admits, with the specification's
    postcondition as fall-through and return post, proves the program. -/
theorem Triple.cholds {s : CSpec} {P : CProgram} {Γ : RGTable Gh} (hΓ : Valid P.table Γ)
    (Pm : State → GAssn Gh)
    (hinit : ∀ σ₀, P.IsEntryState σ₀ → s.pre σ₀ → ∃ g, Pm σ₀ g σ₀)
    (hmain : ∀ σ₀, P.IsEntryState σ₀ → s.pre σ₀ →
      Triple P.table Γ Rl Gu (Pm σ₀) P.main (fun _ => s.post σ₀) (fun _ _ => s.post σ₀)) :
    CHolds s P := by
  intro σ₀ he hpre
  obtain ⟨g, hg⟩ := hinit σ₀ he hpre
  exact csafe_of_safeN (fun n => ⟨g, (hmain σ₀ he hpre).safe (hΓ.validN n) hg⟩)
    (fun _ _ h => h) (fun _ _ _ h => h)

end LHL.Conc.RG
