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
  Procedure calls in rely-guarantee, recursion included.

  ## The frame

  A call `call p(args)` (or `x := call p(args)`) is one step
  (`CStep.call`, `CStep.lcall`): the arguments evaluate to `vs`, and the
  thread goes on as `frame dst ℓ (src proc.body.toC)`, `ℓ` the caller's
  locals, on the callee's entry view `calleeEntry σ.glob proc vs` (the
  caller's shared state, the parameters bound over fresh locals).  The
  body runs statement by statement, interleaved with the other threads.
  Once it has finished, by falling off its end or by `ret`/`retv`, one
  more step (`frameDone`, `frameRet`) puts the caller's locals back (and
  the value into `x`).  Entering and leaving change neither the shared
  state nor the ghost, so they need no guarantee; and the caller's locals
  are saved by the semantics, so no assertion has to carry them across
  the call: what the caller knew of its locals at the call it knows at
  the return.

  `SafeN.frame` is the continuation lemma, as `SafeN.seq` is for
  sequences: a body safe under its own rely `Rb` and guarantee `Gb` makes
  the frame node safe under the caller's `Rl ≤ Rb` and `Gu ≥ Gb`.  A
  finished body waits for the return in its post, which the environment
  must not falsify (`Qb` stable under `Rb`), and a fact `Fr` about the
  ghost and the shared state that the caller's rely and the body's
  guarantee keep is carried across the call.

  ## Recursion

  The rules read the body's specification from the contract table `Γ`
  (`Γ p S`), not from a proof of the body: the triple assumes the table
  for `n` steps (`ValidN F Γ n`) and owes `n + 1`, and the call's entry
  is itself a step, so the body is needed for `n` steps only.  A body's
  own proof may therefore call the procedure, itself or any other in the
  table: `Valid F Γ`, every body deriving every specification the table
  gives it as a triple relative to `Γ`, closes the circle by induction on
  the number of steps (`Valid.validN`, `RG/Triple.lean`).  This is the
  release's sequential `Valid F Γ` (`LHL/WP/WP.lean`: every body derives
  its contract assuming all of them), with the induction on the step
  index in place of the induction on `BigStep`.

  A table is a family (`RGTable Gh := PName → BodySpec Gh → Prop`), so a
  procedure has as many specifications as one likes, parametric in the
  arguments, in logical variables (the contents of a segment before a
  sort), in the calling thread's rely and guarantee.

  `Triple.call_body`, `Triple.lcall_body`: the body's triple given at the
  call site instead (Leanified's `Triple.call`), for calls that need no
  recursion.

  Leanified's `LeanifiedHL/Lang/Conc/RG/Call.lean` covers calls without
  recursion (its `rg-design.md` §0.6 sketches the recursive rule, not
  built there); the table, `ValidN` and the recursive rules are new.
-/
import LHLConc.RG.Rules

namespace LHL.Conc.RG

open LHL LHL.Conc

variable {Gh : Type} {F : ProcTable} {Γ : RGTable Gh} {Rl Gu : Act Gh}
  {P Q : GAssn Gh} {R : Option Int → GAssn Gh}

/-! ## The frame node -/

/-- What the caller owes at the return, in terms of the callee's final
    shared state `γ` and value `mv`: `Q` on the caller's locals `ℓ`, with
    the value stored for `x := call p(…)` (which faults without one). -/
def RetPost (Q : GAssn Gh) (dst : Option Var) (ℓ : Var → Int) (mv : Option Int) (g : Gh)
    (γ : GlobalState) : Prop :=
  match dst, mv with
  | none, _ => Q g { glob := γ, loc := ℓ }
  | some x, some v => Q g { glob := γ, loc := upd ℓ x v }
  | some _, none => False

theorem RetPost.stepSafe {dst : Option Var} {ℓ : Var → Int} {mv : Option Int} {g : Gh}
    {σ : State} {n : Nat} (h : RetPost Q dst ℓ mv g σ.glob) :
    StepSafe Gu (SafeN F Rl Gu Q R n) g σ (returnTo dst ℓ σ.glob mv) := by
  match dst, mv, h with
  | none, _, h => exact ⟨g, .invisible rfl, SafeN.skip h⟩
  | some _, some _, h => exact ⟨g, .invisible rfl, SafeN.skip h⟩

/-- **A callee's frame**, by induction on the index: the body `r`, safe
    under its own rely `Rb` and guarantee `Gb`, runs under
    `frame dst ℓ`.  The caller's environment steps are the body's
    (`Rl ≤ Rb`), the body's steps the caller's (`Gb ≤ Gu`); a finished
    body waits for the return in its stable post `Qb`; `Fr` is kept
    throughout; the return lands in `Q`. -/
theorem SafeN.frame {dst : Option Var} {ℓ : Var → Int} {Rb Gb : Act Gh}
    {Qb : Option Int → GAssn Gh} {Fr : Gh → GlobalState → Prop}
    (hQb : ∀ mv, Stable Rb (Qb mv)) (hRl : Rl ≤ Rb) (hGb : Gb ≤ Gu)
    (hFRl : Rl ≤ Act.preserves Fr) (hFGb : Gb ≤ Act.preserves Fr)
    (hexit : ∀ mv g' τ, Qb mv g' τ → Fr g' τ.glob → RetPost Q dst ℓ mv g' τ.glob) :
    ∀ n r g σ, SafeN F Rb Gb (Qb none) Qb n r g σ → Fr g σ.glob →
      SafeN F Rl Gu Q R n (.frame dst ℓ r) g σ := by
  have hguar : ∀ {g σ g' σ'}, Fr g σ.glob → Guar Gb g σ g' σ' → Fr g' σ'.glob := by
    intro g σ g' σ' hf hg
    rcases hg with ⟨rfl, he⟩ | hu
    · rw [he]; exact hf
    · exact hFGb _ _ _ _ hu hf
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
      intro r g σ hs hf
      refine ⟨nofun, (fun _ e => by cases e), fun res hc => ?_, fun _ g' γ' henv => ?_⟩
      · cases hc with
        | frameStep hc₀ =>
            rename_i res₀
            have hs₀ := hs.2.2.1 res₀ hc₀
            cases res₀ with
            | next r' σ' =>
                obtain ⟨g', hg, hs'⟩ := hs₀
                exact ⟨g', hg.mono hGb, ih r' g' σ' hs' (hguar hf hg)⟩
            | fault _ => exact hs₀
        | frameDone => exact RetPost.stepSafe (hexit none g σ (hs.1 rfl) hf)
        | frameRet => exact RetPost.stepSafe (hexit _ g σ (hs.2.1 _ rfl) hf)
      · exact ih r g' _ (hs.env (hQb none) (hRl _ _ _ _ henv)) (hFRl _ _ _ _ henv hf)

/-- Entering a call: the step to the frame node is safe when the body is
    safe for the remaining steps from its entry view. -/
theorem SafeN.enter {dst : Option Var} {n : Nat} {proc : Proc} {vs : List Int}
    {S : BodySpec Gh} {Fr : Gh → GlobalState → Prop} {g : Gh} {σ : State}
    (hst : ∀ mv, Stable S.rely (S.post mv))
    (hbody : SafeN F S.rely S.guar (S.post none) S.post n (.src proc.body.toC) g
      (calleeEntry σ.glob proc vs))
    (hRl : Rl ≤ S.rely) (hGb : S.guar ≤ Gu) (hf : Fr g σ.glob)
    (hFRl : Rl ≤ Act.preserves Fr) (hFGb : S.guar ≤ Act.preserves Fr)
    (hexit : ∀ mv g' τ, S.post mv g' τ → Fr g' τ.glob → RetPost Q dst σ.loc mv g' τ.glob) :
    StepSafe Gu (SafeN F Rl Gu Q R n) g σ
      (.next (.frame dst σ.loc (.src proc.body.toC)) (calleeEntry σ.glob proc vs)) :=
  ⟨g, .invisible rfl, SafeN.frame hst hRl hGb hFRl hFGb hexit n _ g _ hbody hf⟩

/-! ## What a call site owes -/

/-- The call site's obligations, from ghost `g` and view `σ`, for a body
    specification `S` of `proc` whose body is safe as `Body S` says: the
    precondition at the entry view, the caller's rely and guarantee
    within the body's, a frame fact `Fr` (about the ghost and the shared
    state, kept by the caller's rely and the body's guarantee), and the
    caller's post at the return. -/
def CallOK (Rl Gu : Act Gh) (Q : GAssn Gh) (dst : Option Var) (proc : Proc) (vs : List Int)
    (S : BodySpec Gh) (g : Gh) (σ : State) : Prop :=
  S.pre g (calleeEntry σ.glob proc vs) ∧ Rl ≤ S.rely ∧ S.guar ≤ Gu ∧
    ∃ Fr : Gh → GlobalState → Prop, Fr g σ.glob ∧ Rl ≤ Act.preserves Fr ∧
      S.guar ≤ Act.preserves Fr ∧
      ∀ mv g' τ, S.post mv g' τ → Fr g' τ.glob → RetPost Q dst σ.loc mv g' τ.glob

/-- The steps of a call, `call p(args)` or `x := call p(args)`, from a
    call site that owes `CallOK` for a body that is safe for `n` steps. -/
private theorem call_steps {c : BCmd} {dst : Option Var} {p : PName} {args : List Expr}
    {n : Nat} {g : Gh} {σ : State}
    (hc : (c = .call p args ∧ dst = none) ∨ (∃ x, c = .lcall x p args ∧ dst = some x))
    (h : ∃ vs proc S, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      (∀ mv, Stable S.rely (S.post mv)) ∧
      (∀ g σ, S.pre g σ → SafeN F S.rely S.guar (S.post none) S.post n
        (.src proc.body.toC) g σ) ∧
      CallOK Rl Gu Q dst proc vs S g σ)
    {res : StepRes} (hstep : CStep F (.src (.basic c)) σ res) :
    StepSafe Gu (SafeN F Rl Gu Q R n) g σ res := by
  obtain ⟨vs, proc, S, he, hp, hst, hbody, hpre, hRl, hGb, Fr, hf, hFRl, hFGb, hexit⟩ := h
  rcases hc with ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · cases hstep with
    | call he' hp' =>
        rw [he] at he'; cases he'; rw [hp] at hp'; cases hp'
        exact SafeN.enter hst (hbody g _ hpre) hRl hGb hf hFRl hFGb hexit
    | call_err_args he' => rw [he] at he'; cases he'
    | call_undef _ hp' => rw [hp] at hp'; cases hp'
  · cases hstep with
    | lcall he' hp' =>
        rw [he] at he'; cases he'; rw [hp] at hp'; cases hp'
        exact SafeN.enter hst (hbody g _ hpre) hRl hGb hf hFRl hFGb hexit
    | lcall_err_args he' => rw [he] at he'; cases he'
    | lcall_undef _ hp' => rw [hp] at hp'; cases hp'

/-! ## The rules -/

/-- **Call, by contract** (recursion allowed).  From every ghost and view
    in `P`: the arguments evaluate to `vs`, `p` is defined, the table
    gives it a specification `S`, and the call site owes `CallOK`: `S`'s
    precondition at the callee's entry view, the caller's rely and
    guarantee within `S`'s, a frame fact, and `Q` at the return, on the
    caller's own locals and the callee's final shared state. -/
theorem Triple.call {p : PName} {args : List Expr} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → ∃ vs proc S, evalArgs args σ = .ok vs ∧ F p = some proc ∧ Γ p S ∧
      CallOK Rl Gu Q none proc vs S g σ) :
    Triple F Γ Rl Gu P (.basic (.call p args)) Q R :=
  Triple.of_steps hP (by simp) fun n hΓ g σ hp _ hc => by
    obtain ⟨vs, proc, S, he, hp', hS, hok⟩ := h g σ hp
    obtain ⟨proc', hp'', hst, hbody⟩ := hΓ p S hS
    rw [hp'] at hp''; cases hp''
    exact call_steps (.inl ⟨rfl, rfl⟩) ⟨vs, proc, S, he, hp', hst, hbody, hok⟩ hc

/-- **Call with a result, by contract** (recursion allowed):
    `x := call p(args)`, the value the callee returns stored in `x`. -/
theorem Triple.lcall {x : Var} {p : PName} {args : List Expr} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → ∃ vs proc S, evalArgs args σ = .ok vs ∧ F p = some proc ∧ Γ p S ∧
      CallOK Rl Gu Q (some x) proc vs S g σ) :
    Triple F Γ Rl Gu P (.basic (.lcall x p args)) Q R :=
  Triple.of_steps hP (by simp) fun n hΓ g σ hp _ hc => by
    obtain ⟨vs, proc, S, he, hp', hS, hok⟩ := h g σ hp
    obtain ⟨proc', hp'', hst, hbody⟩ := hΓ p S hS
    rw [hp'] at hp''; cases hp''
    exact call_steps (.inr ⟨x, rfl, rfl⟩) ⟨vs, proc, S, he, hp', hst, hbody, hok⟩ hc

/-- **Call, the body's triple given at the call site** (no recursion
    through this call; the body may still call procedures of `Γ`). -/
theorem Triple.call_body {p : PName} {args : List Expr} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → ∃ vs proc S, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      (∀ mv, Stable S.rely (S.post mv)) ∧
      Triple F Γ S.rely S.guar S.pre proc.body.toC (S.post none) S.post ∧
      CallOK Rl Gu Q none proc vs S g σ) :
    Triple F Γ Rl Gu P (.basic (.call p args)) Q R :=
  Triple.of_steps hP (by simp) fun n hΓ g σ hp _ hc => by
    obtain ⟨vs, proc, S, he, hp', hst, hb, hok⟩ := h g σ hp
    exact call_steps (.inl ⟨rfl, rfl⟩)
      ⟨vs, proc, S, he, hp', hst, fun _ _ hpre => hb.safe' hΓ hpre, hok⟩ hc

/-- **Call with a result, the body's triple given at the call site.** -/
theorem Triple.lcall_body {x : Var} {p : PName} {args : List Expr} (hP : Stable Rl P)
    (h : ∀ g σ, P g σ → ∃ vs proc S, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      (∀ mv, Stable S.rely (S.post mv)) ∧
      Triple F Γ S.rely S.guar S.pre proc.body.toC (S.post none) S.post ∧
      CallOK Rl Gu Q (some x) proc vs S g σ) :
    Triple F Γ Rl Gu P (.basic (.lcall x p args)) Q R :=
  Triple.of_steps hP (by simp) fun n hΓ g σ hp _ hc => by
    obtain ⟨vs, proc, S, he, hp', hst, hb, hok⟩ := h g σ hp
    exact call_steps (.inr ⟨x, rfl, rfl⟩)
      ⟨vs, proc, S, he, hp', hst, fun _ _ hpre => hb.safe' hΓ hpre, hok⟩ hc

/-! ## Building `CallOK` -/

/-- `CallOK` without a frame fact: the body's post alone gives the
    caller's. -/
theorem CallOK.intro {dst : Option Var} {proc : Proc} {vs : List Int} {S : BodySpec Gh}
    {g : Gh} {σ : State} (hpre : S.pre g (calleeEntry σ.glob proc vs)) (hRl : Rl ≤ S.rely)
    (hGu : S.guar ≤ Gu)
    (hexit : ∀ mv g' τ, S.post mv g' τ → RetPost Q dst σ.loc mv g' τ.glob) :
    CallOK Rl Gu Q dst proc vs S g σ :=
  ⟨hpre, hRl, hGu, fun _ _ => True, trivial, fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ => trivial, fun mv g' τ hq _ => hexit mv g' τ hq⟩

/-- `CallOK` with a frame fact `Fr`. -/
theorem CallOK.framed {dst : Option Var} {proc : Proc} {vs : List Int} {S : BodySpec Gh}
    {g : Gh} {σ : State} (Fr : Gh → GlobalState → Prop)
    (hpre : S.pre g (calleeEntry σ.glob proc vs)) (hRl : Rl ≤ S.rely) (hGu : S.guar ≤ Gu)
    (hf : Fr g σ.glob) (hFRl : Rl ≤ Act.preserves Fr) (hFGb : S.guar ≤ Act.preserves Fr)
    (hexit : ∀ mv g' τ, S.post mv g' τ → Fr g' τ.glob → RetPost Q dst σ.loc mv g' τ.glob) :
    CallOK Rl Gu Q dst proc vs S g σ :=
  ⟨hpre, hRl, hGu, Fr, hf, hFRl, hFGb, hexit⟩

@[simp] theorem RetPost.dst_none {ℓ : Var → Int} {mv : Option Int} {g : Gh} {γ : GlobalState} :
    RetPost Q none ℓ mv g γ ↔ Q g { glob := γ, loc := ℓ } := by
  cases mv <;> rfl

@[simp] theorem RetPost.some_some {x : Var} {ℓ : Var → Int} {v : Int} {g : Gh}
    {γ : GlobalState} : RetPost Q (some x) ℓ (some v) g γ ↔ Q g { glob := γ, loc := upd ℓ x v } :=
  Iff.rfl

@[simp] theorem RetPost.some_none {x : Var} {ℓ : Var → Int} {g : Gh} {γ : GlobalState} :
    RetPost Q (some x) ℓ none g γ ↔ False :=
  Iff.rfl

end LHL.Conc.RG
