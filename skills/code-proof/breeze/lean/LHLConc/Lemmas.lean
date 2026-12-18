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
  Derived facts about `CStep` and `Reach`: the multi-step closure, steps
  lifted through a context (sequence, call frame, either branch of a
  `par`), and the inversions those need.  Kept out of
  `LHLConc/Semantics.lean`, which holds no theorem.

  Ported from Leanified's `LeanifiedHL/Lang/Conc/Lemmas.lean`, with the
  `par` lifting added.
-/
import LHLConc.Semantics

namespace LHL.Conc

open LHL

variable {F : ProcTable}

/-! ## The multi-step closure -/

/-- Zero or more steps that keep the program going. -/
inductive Steps (F : ProcTable) : Rt → State → Rt → State → Prop where
  | refl {r σ} : Steps F r σ r σ
  | step {r σ r' σ' r'' σ''} :
      CStep F r σ (.next r' σ') → Steps F r' σ' r'' σ'' → Steps F r σ r'' σ''

namespace Steps

theorem single {r σ r' σ'} (h : CStep F r σ (.next r' σ')) : Steps F r σ r' σ' :=
  .step h .refl

theorem trans {r σ r' σ' r'' σ''} (h₁ : Steps F r σ r' σ')
    (h₂ : Steps F r' σ' r'' σ'') : Steps F r σ r'' σ'' := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

/-- Steps of the first part are steps of a sequence. -/
theorem seq {r σ r' σ'} (c : CCmd) (h : Steps F r σ r' σ') :
    Steps F (.seq r c) σ (.seq r' c) σ' := by
  induction h with
  | refl => exact .refl
  | step h _ ih => exact .step (CStep.seqStep (c := c) h) ih

/-- Steps of a callee are steps of the call. -/
theorem frame {r σ r' σ'} (dst : Option Var) (ℓ : Var → Int) (h : Steps F r σ r' σ') :
    Steps F (.frame dst ℓ r) σ (.frame dst ℓ r') σ' := by
  induction h with
  | refl => exact .refl
  | step h _ ih => exact .step (CStep.frameStep (dst := dst) (ℓ := ℓ) h) ih

/-- Steps of the left branch are steps of the `par` node: the parent's
    locals `l` do not move, the shared state follows the branch. -/
theorem parLeft {r τ r' τ'} (l ℓ₂ : Var → Int) (r₂ : Rt) (h : Steps F r τ r' τ') :
    Steps F (.par τ.loc r ℓ₂ r₂) { glob := τ.glob, loc := l }
      (.par τ'.loc r' ℓ₂ r₂) { glob := τ'.glob, loc := l } := by
  induction h with
  | refl => exact .refl
  | step h _ ih =>
      exact .step (CStep.parLeft (ℓ₂ := ℓ₂) (r₂ := r₂) (σ := { glob := _, loc := l }) h) ih

/-- Steps of the right branch are steps of the `par` node. -/
theorem parRight {r τ r' τ'} (l ℓ₁ : Var → Int) (r₁ : Rt) (h : Steps F r τ r' τ') :
    Steps F (.par ℓ₁ r₁ τ.loc r) { glob := τ.glob, loc := l }
      (.par ℓ₁ r₁ τ'.loc r') { glob := τ'.glob, loc := l } := by
  induction h with
  | refl => exact .refl
  | step h _ ih =>
      exact .step (CStep.parRight (ℓ₁ := ℓ₁) (r₁ := r₁) (σ := { glob := _, loc := l }) h) ih

end Steps

/-- Prefix an execution with steps. -/
theorem Reach.of_steps {r σ r' σ' o} (h₁ : Steps F r σ r' σ')
    (h₂ : Reach F r' σ' o) : Reach F r σ o := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

/-- Safety is kept backwards along steps' converse: what is safe before
    some steps is safe after them. -/
theorem CSafe.of_steps {r σ r' σ' Q} (h₁ : Steps F r σ r' σ') (h : CSafe F r σ Q) :
    CSafe F r' σ' Q :=
  fun o ho => h o (Reach.of_steps h₁ ho)

/-! ## Faults in context -/

theorem CStep.seq_fault {r σ c k} (h : CStep F r σ (.fault k)) :
    CStep F (.seq r c) σ (.fault k) :=
  CStep.seqStep h

theorem CStep.frame_fault {r σ dst ℓ k} (h : CStep F r σ (.fault k)) :
    CStep F (.frame dst ℓ r) σ (.fault k) :=
  CStep.frameStep h

theorem CStep.parLeft_fault {r σ ℓ₁ ℓ₂ r₂ k}
    (h : CStep F r { glob := σ.glob, loc := ℓ₁ } (.fault k)) :
    CStep F (.par ℓ₁ r ℓ₂ r₂) σ (.fault k) :=
  CStep.parLeft h

theorem CStep.parRight_fault {r σ ℓ₁ r₁ ℓ₂ k}
    (h : CStep F r { glob := σ.glob, loc := ℓ₂ } (.fault k)) :
    CStep F (.par ℓ₁ r₁ ℓ₂ r) σ (.fault k) :=
  CStep.parRight h

/-! ## Atomic blocks -/

/-- An atomic block that falls off its end is a step to `skip`. -/
theorem CStep.atomic_ok {c σ σ'} (h : BigStep F c σ (.ok (.ok σ'))) :
    CStep F (.src (.atomic c)) σ (.next (.src (.basic .skip)) σ') :=
  .atomic h

/-- An `await` whose guard holds and whose body falls off its end is a
    step to `skip`. -/
theorem CStep.await_ok {b c σ σ'} (hb : evalBExpr b σ = .ok true)
    (h : BigStep F c σ (.ok (.ok σ'))) :
    CStep F (.src (.await b c)) σ (.next (.src (.basic .skip)) σ') :=
  .await hb h

/-! ## Inversions -/

theorem StepRes.mapRt_eq_next {f : Rt → Rt} {res : StepRes} {r σ}
    (h : res.mapRt f = .next r σ) : ∃ r₀, res = .next r₀ σ ∧ r = f r₀ := by
  cases res with
  | next r₀ σ₀ => cases h; exact ⟨r₀, rfl, rfl⟩
  | fault _ => cases h

theorem StepRes.mapRt_eq_fault {f : Rt → Rt} {res : StepRes} {k}
    (h : res.mapRt f = .fault k) : res = .fault k := by
  cases res <;> cases h <;> rfl

theorem StepRes.inPar_eq_next {σ : State} {place : Rt → (Var → Int) → Rt} {res : StepRes}
    {r σ'} (h : res.inPar σ place = .next r σ') :
    ∃ r₀ τ, res = .next r₀ τ ∧ r = place r₀ τ.loc ∧ σ' = { glob := τ.glob, loc := σ.loc } := by
  cases res with
  | next r₀ τ => cases h; exact ⟨r₀, τ, rfl, rfl, rfl⟩
  | fault _ => cases h

theorem StepRes.inPar_eq_fault {σ : State} {place : Rt → (Var → Int) → Rt} {res : StepRes}
    {k} (h : res.inPar σ place = .fault k) : res = .fault k := by
  cases res <;> cases h <;> rfl

theorem StepRes.ofBigStep_eq_next {o : Except Fault Exit} {r σ}
    (h : StepRes.ofBigStep o = .next r σ) :
    (o = .ok (.ok σ) ∧ r = .src (.basic .skip)) ∨ ∃ mv, o = .ok (.ret mv σ) ∧ r = .ret mv := by
  match o, h with
  | .ok (.ok _), h => cases h; exact .inl ⟨rfl, rfl⟩
  | .ok (.ret mv _), h => cases h; exact .inr ⟨mv, rfl, rfl⟩

theorem StepRes.ofBigStep_eq_fault {o : Except Fault Exit} {k}
    (h : StepRes.ofBigStep o = .fault k) : o = .error k := by
  match o, h with
  | .error _, h => cases h; rfl

theorem Rt.isDone_iff {r : Rt} :
    r.isDone = true ↔ r = .src (.basic .skip) ∨ ∃ mv, r = .ret mv := by
  constructor
  · intro h
    match r, h with
    | .src (.basic .skip), _ => exact .inl rfl
    | .ret mv, _ => exact .inr ⟨mv, rfl⟩
  · rintro (rfl | ⟨mv, rfl⟩) <;> rfl

/-- A finished thread takes no step. -/
theorem CStep.not_done {r σ res} (h : CStep F r σ res) : r.isDone = false := by
  cases h <;> rfl

theorem Reach.done_inv {r σ o} (hd : r.isDone = true) (h : Reach F r σ o) : o = .ok σ := by
  cases h with
  | done _ => rfl
  | step hs _ => rw [hs.not_done] at hd; cases hd
  | fault hs => rw [hs.not_done] at hd; cases hd

/-- An execution is steps to a finished term, or steps to a fault. -/
theorem Reach.iff_steps {r σ o} :
    Reach F r σ o ↔
      (∃ r' σ', Steps F r σ r' σ' ∧ r'.isDone = true ∧ o = .ok σ') ∨
      (∃ r' σ' k, Steps F r σ r' σ' ∧ CStep F r' σ' (.fault k) ∧ o = .error k) := by
  constructor
  · intro h
    induction h with
    | done hd => exact .inl ⟨_, _, .refl, hd, rfl⟩
    | step hs _ ih =>
        rcases ih with ⟨r', σ', hss, hd, rfl⟩ | ⟨r', σ', k, hss, hf, rfl⟩
        · exact .inl ⟨r', σ', .step hs hss, hd, rfl⟩
        · exact .inr ⟨r', σ', k, .step hs hss, hf, rfl⟩
    | fault hf => exact .inr ⟨_, _, _, .refl, hf, rfl⟩
  · rintro (⟨r', σ', hss, hd, rfl⟩ | ⟨r', σ', k, hss, hf, rfl⟩)
    · exact Reach.of_steps hss (.done hd)
    · exact Reach.of_steps hss (.fault hf)

/-! ## Steps by the shape of the term -/

/-- A step of a sequence: a step of its first part in context, the end
    of a finished first part, or a return skipping the rest. -/
theorem CStep.seq_inv {r c σ res} (h : CStep F (.seq r c) σ res) :
    (∃ res₀, CStep F r σ res₀ ∧ res = res₀.mapRt (.seq · c)) ∨
    (r = .src (.basic .skip) ∧ res = .next (.src c) σ) ∨
    (∃ mv, r = .ret mv ∧ res = .next (.ret mv) σ) := by
  cases h with
  | seqStep h => exact .inl ⟨_, h, rfl⟩
  | seqDone => exact .inr (.inl ⟨rfl, rfl⟩)
  | seqRet => exact .inr (.inr ⟨_, rfl, rfl⟩)

/-- A step of a call: a step of the callee in context, or the return to
    the caller once the callee has finished. -/
theorem CStep.frame_inv {dst ℓ r σ res} (h : CStep F (.frame dst ℓ r) σ res) :
    (∃ res₀, CStep F r σ res₀ ∧ res = res₀.mapRt (.frame dst ℓ ·)) ∨
    (r = .src (.basic .skip) ∧ res = returnTo dst ℓ σ.glob none) ∨
    (∃ mv, r = .ret mv ∧ res = returnTo dst ℓ σ.glob mv) := by
  cases h with
  | frameStep h => exact .inl ⟨_, h, rfl⟩
  | frameDone => exact .inr (.inl ⟨rfl, rfl⟩)
  | frameRet => exact .inr (.inr ⟨_, rfl, rfl⟩)

/-- A step of a `par` node: a step of either branch, on its own view, or
    the join. -/
theorem CStep.par_inv {ℓ₁ r₁ ℓ₂ r₂ σ res} (h : CStep F (.par ℓ₁ r₁ ℓ₂ r₂) σ res) :
    (∃ res₁, CStep F r₁ { glob := σ.glob, loc := ℓ₁ } res₁ ∧
      res = res₁.inPar σ (fun r ℓ => .par ℓ r ℓ₂ r₂)) ∨
    (∃ res₂, CStep F r₂ { glob := σ.glob, loc := ℓ₂ } res₂ ∧
      res = res₂.inPar σ (fun r ℓ => .par ℓ₁ r₁ ℓ r)) ∨
    (r₁.isDone = true ∧ r₂.isDone = true ∧
      res = .next (.src (.basic .skip)) { glob := σ.glob, loc := ℓ₁ }) := by
  cases h with
  | parLeft h => exact .inl ⟨_, h, rfl⟩
  | parRight h => exact .inr (.inl ⟨_, h, rfl⟩)
  | parDone h₁ h₂ => exact .inr (.inr ⟨h₁, h₂, rfl⟩)

/-! ## Safety from an invariant -/

/-- A property of configurations that holds at the start, is kept by
    every step, never allows a fault, and gives `Q` at a finished term,
    makes the start safe for `Q`. -/
theorem CSafe.of_invariant (Inv : Rt → State → Prop) {r σ} {Q : State → Prop}
    (h0 : Inv r σ)
    (hstep : ∀ r σ r' σ', Inv r σ → CStep F r σ (.next r' σ') → Inv r' σ')
    (hfault : ∀ r σ k, Inv r σ → ¬ CStep F r σ (.fault k))
    (hdone : ∀ r σ, Inv r σ → r.isDone = true → Q σ) :
    CSafe F r σ Q := by
  intro o ho
  induction ho with
  | done hd => exact ⟨_, rfl, hdone _ _ h0 hd⟩
  | step hs _ ih => exact ih (hstep _ _ _ _ h0 hs)
  | fault hf => exact absurd hf (hfault _ _ _ h0)

end LHL.Conc
