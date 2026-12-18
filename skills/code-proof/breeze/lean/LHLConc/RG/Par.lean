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
  Parallel composition: the rely-guarantee `par` rule.

  `C₁ ∥ C₂` starts both branches with copies of the parent's locals, so
  from the parent's ghost and view: `P → P₁ ∧ P₂`.  Each branch relies on
  the parent's rely and on its sibling's guarantee (`Rl ⊔ G₂ ≤ R₁`), and
  the parent guarantees what either branch does (`G₁ ⊔ G₂ ≤ Gu`).  A
  finished branch waits for its sibling while the others act, so its post
  must be stable under its rely.  A branch's `ret` ends the branch, so its
  return post is its post.  The fork and the join change neither the
  ghost nor the shared state.  At the join the parent goes on with the
  left branch's locals (`CStep.parDone`); the right branch's post is read
  on its own view, which has the same shared state.

  The proof is `SafeN.par`, by induction on the index: a step of one
  branch is a step of the parent and an environment step of the other,
  an environment step of the parent is one of each branch, and the join
  is the two posts.

  Ported from Leanified's `LeanifiedHL/Lang/Conc/RG/Par.lean` (its trees
  of threads, `PTree`, are left out: neither program of this library
  nests more than two threads).
-/
import LHLConc.RG.Rules

namespace LHL.Conc.RG

open LHL LHL.Conc

variable {Gh : Type} {F : ProcTable} {Γ : RGTable Gh}
  {Rl Gu R₁ R₂ G₁ G₂ : Act Gh} {P P₁ P₂ Q Q₁ Q₂ : GAssn Gh} {R : Option Int → GAssn Gh}

/-- **The `par` node**, by induction on the index: two branches, each
    safe under its own rely and guarantee on its own view (the parent's
    shared state, its own locals), make a safe parent. -/
theorem SafeN.par (hQ₁ : Stable R₁ Q₁) (hQ₂ : Stable R₂ Q₂) (hR₁ : Rl ⊔ G₂ ≤ R₁)
    (hR₂ : Rl ⊔ G₁ ≤ R₂) (hG : G₁ ⊔ G₂ ≤ Gu)
    (hjoin : ∀ g σ ℓ, Q₁ g σ → Q₂ g { glob := σ.glob, loc := ℓ } → Q g σ) :
    ∀ n ℓ₁ r₁ ℓ₂ r₂ g (σ : State),
      SafeN F R₁ G₁ Q₁ (fun _ => Q₁) n r₁ g { glob := σ.glob, loc := ℓ₁ } →
      SafeN F R₂ G₂ Q₂ (fun _ => Q₂) n r₂ g { glob := σ.glob, loc := ℓ₂ } →
      SafeN F Rl Gu Q R n (.par ℓ₁ r₁ ℓ₂ r₂) g σ := by
  obtain ⟨hRl₁, hG₂⟩ := Act.sup_le_iff.1 hR₁
  obtain ⟨hRl₂, hG₁⟩ := Act.sup_le_iff.1 hR₂
  obtain ⟨hGu₁, hGu₂⟩ := Act.sup_le_iff.1 hG
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
      intro ℓ₁ r₁ ℓ₂ r₂ g σ hs₁ hs₂
      refine ⟨nofun, (fun _ e => by cases e), fun res hc => ?_, fun _ g' γ' henv => ?_⟩
      · cases hc with
        | parLeft hc₁ =>
            rename_i res₁
            have hs := hs₁.2.2.1 res₁ hc₁
            cases res₁ with
            | next r₁' σ₁' =>
                obtain ⟨g', hg, hs₁'⟩ := hs
                refine ⟨g', hg.mono hGu₁, ih _ _ _ _ g' _ hs₁' ?_⟩
                rcases hg with ⟨rfl, he⟩ | hu
                · simp only at he ⊢; rw [he]; exact hs₂.succ
                · exact hs₂.env hQ₂ (hG₁ _ _ _ _ hu)
            | fault _ => exact hs
        | parRight hc₂ =>
            rename_i res₂
            have hs := hs₂.2.2.1 res₂ hc₂
            cases res₂ with
            | next r₂' σ₂' =>
                obtain ⟨g', hg, hs₂'⟩ := hs
                refine ⟨g', hg.mono hGu₂, ih _ _ _ _ g' _ ?_ hs₂'⟩
                rcases hg with ⟨rfl, he⟩ | hu
                · simp only at he ⊢; rw [he]; exact hs₁.succ
                · exact hs₁.env hQ₁ (hG₂ _ _ _ _ hu)
            | fault _ => exact hs
        | parDone hd₁ hd₂ =>
            refine ⟨g, .refl, SafeN.skip ?_⟩
            refine hjoin g _ ℓ₂ ?_ ?_
            · rcases hs₁.done hd₁ with h | ⟨_, h⟩ <;> exact h
            · rcases hs₂.done hd₂ with h | ⟨_, h⟩ <;> exact h
      · exact ih _ _ _ _ g' _ (hs₁.env hQ₁ (hRl₁ _ _ _ _ henv)) (hs₂.env hQ₂ (hRl₂ _ _ _ _ henv))

/-- **Parallel composition.**  Both branches start from the parent's ghost
    and view; each relies on the parent's rely and its sibling's
    guarantee; the parent guarantees what either does; finished branches
    wait in stable posts; the join continues with the left branch's
    locals, the right branch's post read on a view with the same shared
    state. -/
theorem Triple.par {C₁ C₂ : CCmd}
    (h₁ : Triple F Γ R₁ G₁ P₁ C₁ Q₁ (fun _ => Q₁)) (h₂ : Triple F Γ R₂ G₂ P₂ C₂ Q₂ (fun _ => Q₂))
    (hQ₁ : Stable R₁ Q₁) (hQ₂ : Stable R₂ Q₂)
    (hR₁ : Rl ⊔ G₂ ≤ R₁) (hR₂ : Rl ⊔ G₁ ≤ R₂) (hG : G₁ ⊔ G₂ ≤ Gu)
    (hP : Stable Rl P) (hPP : ∀ g σ, P g σ → P₁ g σ ∧ P₂ g σ)
    (hjoin : ∀ g σ ℓ, Q₁ g σ → Q₂ g { glob := σ.glob, loc := ℓ } → Q g σ) :
    Triple F Γ Rl Gu P (.par C₁ C₂) Q R :=
  Triple.of_steps hP nofun fun n hΓ g σ hp res hc => by
    cases hc
    obtain ⟨hp₁, hp₂⟩ := hPP g σ hp
    exact ⟨g, .refl, SafeN.par hQ₁ hQ₂ hR₁ hR₂ hG hjoin n _ _ _ _ g σ
      (h₁.safe' hΓ hp₁) (h₂.safe' hΓ hp₂)⟩

/-- **Two threads indexed by `Bool`**, `T false ∥ T true`, each relying on
    the outer rely and on the other's guarantee.  With `T` constant, one
    thread proof covers both. -/
theorem Triple.par_bool {T : Bool → CCmd} {Rs Gs : Bool → Act Gh} {Ps Qs : Bool → GAssn Gh}
    (hT : ∀ b, Triple F Γ (Rs b) (Gs b) (Ps b) (T b) (Qs b) (fun _ => Qs b))
    (hQ : ∀ b, Stable (Rs b) (Qs b))
    (hRl : ∀ b, Rl ≤ Rs b) (hRG : ∀ b, Gs (!b) ≤ Rs b) (hG : ∀ b, Gs b ≤ Gu)
    (hP : Stable Rl P) (hPP : ∀ g σ, P g σ → ∀ b, Ps b g σ)
    (hjoin : ∀ g σ ℓ, Qs false g σ → Qs true g { glob := σ.glob, loc := ℓ } → Q g σ) :
    Triple F Γ Rl Gu P (.par (T false) (T true)) Q R :=
  Triple.par (hT false) (hT true) (hQ false) (hQ true)
    (Act.sup_le (hRl false) (hRG false)) (Act.sup_le (hRl true) (hRG true))
    (Act.sup_le (hG false) (hG true)) hP (fun g σ hp => ⟨hPP g σ hp false, hPP g σ hp true⟩)
    hjoin

end LHL.Conc.RG
