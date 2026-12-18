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
  Rely-guarantee assertions and actions, and stability.

  An assertion (`GAssn Gh`) reads a ghost value and a thread's view: the
  shared state `σ.glob` (global scalars and arrays) and the thread's own
  locals `σ.loc`.  An action (`Act Gh`) relates the ghost and the shared
  state before a step to those after it.  A rely is the actions a
  thread's environment may take, a guarantee those the thread itself may
  take.

  Actions read the shared state only, by their type: the release keeps
  locals and globals apart (`LHL.State`), so another thread's step can
  never touch my locals, and a relation never needs to say so.  This is
  where the port departs most from Leanified, whose states mix shared and
  private names in one store and whose relations read views through
  `merge` (`LeanifiedHL/Lang/Conc/RG/Assn.lean`); `merge`, `SharedOnly`
  and `LocalOnly` have no counterpart here.

  Actions are ordered pointwise (`≤`), with joins `⊔`, meets `⊓`, `⊥` (no
  step: the rely of a closed system) and `⊤` (any step: the guarantee
  nobody checks).  The release has no Mathlib, so the four are notations
  scoped to this namespace (`open LHL.Conc.RG` brings them in).

  `Stable Rl A`: `A` survives every environment step `Rl` allows.  One
  step is enough: stability under one is stability under any number.

  Vocabulary, joined by `⊓`: `Act.preserves I` (the step keeps `I`),
  `Act.ends I` (it ends in `I`), `Act.ghostSame f` (the ghost's part `f`
  stays), `Act.varSame gx`, `Act.arrSame a` (a global scalar, an array
  keeps its value), `Act.others Gs i` (some other thread's guarantee).
-/
import LHLConc.Lemmas

namespace LHL.Conc.RG

open LHL LHL.Conc

/-- An assertion: about a ghost value and a thread's view. -/
abbrev GAssn (Gh : Type) := Gh → State → Prop

/-- An action: the ghost and the shared state before a step, and after. -/
abbrev Act (Gh : Type) := Gh → GlobalState → Gh → GlobalState → Prop

variable {Gh : Type}

/-! ## The lattice of actions -/

namespace Act

/-- No step at all: the rely of a closed system. -/
def bot : Act Gh := fun _ _ _ _ => False

/-- Any step: the guarantee of a closed system, which nobody checks. -/
def top : Act Gh := fun _ _ _ _ => True

/-- A step of either. -/
def sup (A B : Act Gh) : Act Gh := fun g γ g' γ' => A g γ g' γ' ∨ B g γ g' γ'

/-- A step of both. -/
def inf (A B : Act Gh) : Act Gh := fun g γ g' γ' => A g γ g' γ' ∧ B g γ g' γ'

/-- Every `A` step is a `B` step. -/
def le (A B : Act Gh) : Prop := ∀ g γ g' γ', A g γ g' γ' → B g γ g' γ'

instance : LE (Act Gh) := ⟨le⟩

end Act

@[inherit_doc] scoped infixl:68 " ⊔ " => Act.sup
@[inherit_doc] scoped infixl:69 " ⊓ " => Act.inf
@[inherit_doc] scoped notation "⊥" => Act.bot
@[inherit_doc] scoped notation "⊤" => Act.top

namespace Act

variable {A B C : Act Gh} {g g' : Gh} {γ γ' : GlobalState}

@[simp] theorem bot_apply : (⊥ : Act Gh) g γ g' γ' ↔ False := Iff.rfl
@[simp] theorem top_apply : (⊤ : Act Gh) g γ g' γ' ↔ True := Iff.rfl
@[simp] theorem sup_apply : (A ⊔ B) g γ g' γ' ↔ A g γ g' γ' ∨ B g γ g' γ' := Iff.rfl
@[simp] theorem inf_apply : (A ⊓ B) g γ g' γ' ↔ A g γ g' γ' ∧ B g γ g' γ' := Iff.rfl

theorem le_def : A ≤ B ↔ ∀ g γ g' γ', A g γ g' γ' → B g γ g' γ' := Iff.rfl

@[refl] theorem le_refl (A : Act Gh) : A ≤ A := fun _ _ _ _ h => h

theorem le_trans (h₁ : A ≤ B) (h₂ : B ≤ C) : A ≤ C :=
  fun _ _ _ _ h => h₂ _ _ _ _ (h₁ _ _ _ _ h)

@[simp] theorem bot_le (A : Act Gh) : ⊥ ≤ A := fun _ _ _ _ h => h.elim
@[simp] theorem le_top (A : Act Gh) : A ≤ ⊤ := fun _ _ _ _ _ => trivial

theorem le_sup_left : A ≤ A ⊔ B := fun _ _ _ _ h => .inl h
theorem le_sup_right : B ≤ A ⊔ B := fun _ _ _ _ h => .inr h

@[simp] theorem sup_le_iff : A ⊔ B ≤ C ↔ A ≤ C ∧ B ≤ C :=
  ⟨fun h => ⟨fun _ _ _ _ ha => h _ _ _ _ (.inl ha), fun _ _ _ _ hb => h _ _ _ _ (.inr hb)⟩,
   fun ⟨ha, hb⟩ _ _ _ _ h => h.elim (ha _ _ _ _) (hb _ _ _ _)⟩

theorem sup_le (ha : A ≤ C) (hb : B ≤ C) : A ⊔ B ≤ C := sup_le_iff.2 ⟨ha, hb⟩

theorem inf_le_left : A ⊓ B ≤ A := fun _ _ _ _ h => h.1
theorem inf_le_right : A ⊓ B ≤ B := fun _ _ _ _ h => h.2

@[simp] theorem le_inf_iff : A ≤ B ⊓ C ↔ A ≤ B ∧ A ≤ C :=
  ⟨fun h => ⟨fun _ _ _ _ ha => (h _ _ _ _ ha).1, fun _ _ _ _ ha => (h _ _ _ _ ha).2⟩,
   fun ⟨hb, hc⟩ _ _ _ _ h => ⟨hb _ _ _ _ h, hc _ _ _ _ h⟩⟩

theorem le_inf (hb : A ≤ B) (hc : A ≤ C) : A ≤ B ⊓ C := le_inf_iff.2 ⟨hb, hc⟩

/-- `⊥ ⊔ A ≤ B` from `A ≤ B`: the outer rely of a closed system adds
    nothing to a branch's rely. -/
theorem bot_sup_le (h : A ≤ B) : ⊥ ⊔ A ≤ B := sup_le (bot_le _) h

end Act

/-! ## Vocabulary -/

namespace Act

/-- The step keeps `I`. -/
def preserves (I : Gh → GlobalState → Prop) : Act Gh := fun g γ g' γ' => I g γ → I g' γ'

/-- The step ends in `I`, whatever held before it: the form of
    `preserves I` to prefer when `I` has quantifiers. -/
def ends (I : Gh → GlobalState → Prop) : Act Gh := fun _ _ g' γ' => I g' γ'

/-- The ghost's part `f` stays. -/
def ghostSame {β : Type} (f : Gh → β) : Act Gh := fun g _ g' _ => f g' = f g

/-- The global scalar `gx` keeps its value. -/
def varSame (gx : GVar) : Act Gh := fun _ γ _ γ' => γ'.vars gx = γ.vars gx

/-- The array `a` keeps its contents (and so its length). -/
def arrSame (a : GAVar) : Act Gh := fun _ γ _ γ' => γ'.arrs a = γ.arrs a

/-- A step of some thread other than `i`, the threads' guarantees being
    `Gs`: the usual rely of thread `i`. -/
def others {ι : Type} (Gs : ι → Act Gh) (i : ι) : Act Gh :=
  fun g γ g' γ' => ∃ j, j ≠ i ∧ Gs j g γ g' γ'

variable {I : Gh → GlobalState → Prop} {g g' : Gh} {γ γ' : GlobalState}

@[simp] theorem preserves_apply : preserves I g γ g' γ' ↔ (I g γ → I g' γ') := Iff.rfl
@[simp] theorem ends_apply : ends I g γ g' γ' ↔ I g' γ' := Iff.rfl
@[simp] theorem ghostSame_apply {β : Type} {f : Gh → β} :
    ghostSame f g γ g' γ' ↔ f g' = f g := Iff.rfl
@[simp] theorem varSame_apply {gx : GVar} :
    (varSame gx : Act Gh) g γ g' γ' ↔ γ'.vars gx = γ.vars gx := Iff.rfl
@[simp] theorem arrSame_apply {a : GAVar} :
    (arrSame a : Act Gh) g γ g' γ' ↔ γ'.arrs a = γ.arrs a := Iff.rfl
@[simp] theorem others_apply {ι : Type} {Gs : ι → Act Gh} {i : ι} :
    others Gs i g γ g' γ' ↔ ∃ j, j ≠ i ∧ Gs j g γ g' γ' := Iff.rfl

theorem ends_le_preserves (I : Gh → GlobalState → Prop) : ends I ≤ preserves I :=
  fun _ _ _ _ h _ => h

/-- Another thread's guarantee is in thread `i`'s rely `others Gs i`. -/
theorem le_others {ι : Type} {Gs : ι → Act Gh} {i j : ι} (h : j ≠ i) : Gs j ≤ others Gs i :=
  fun _ _ _ _ hj => ⟨j, h, hj⟩

end Act

/-! ## Stability -/

/-- The view after an environment step: the new shared state, my own
    locals. -/
abbrev _root_.LHL.State.withGlob (σ : State) (γ : GlobalState) : State := { glob := γ, loc := σ.loc }

/-- `A` survives every environment step `Rl` allows: from my view `σ`, an
    `Rl` action on the shared state (and the ghost) leaves me in the view
    with the new shared state and my locals. -/
def Stable (Rl : Act Gh) (A : GAssn Gh) : Prop :=
  ∀ g σ g' γ', A g σ → Rl g σ.glob g' γ' → A g' (σ.withGlob γ')

variable {Rl Rl' R₁ R₂ : Act Gh} {A B : GAssn Gh}

theorem Stable.mono (h : Rl ≤ Rl') (hs : Stable Rl' A) : Stable Rl A :=
  fun _ _ _ _ hA hr => hs _ _ _ _ hA (h _ _ _ _ hr)

@[simp] theorem Stable.bot : Stable ⊥ A := fun _ _ _ _ _ h => h.elim

theorem Stable.sup (h₁ : Stable R₁ A) (h₂ : Stable R₂ A) : Stable (R₁ ⊔ R₂) A :=
  fun _ _ _ _ hA hr => hr.elim (h₁ _ _ _ _ hA) (h₂ _ _ _ _ hA)

theorem Stable.const (p : Prop) : Stable Rl (fun (_ : Gh) _ => p) := fun _ _ _ _ hp _ => hp

theorem Stable.and (hA : Stable Rl A) (hB : Stable Rl B) :
    Stable Rl (fun g σ => A g σ ∧ B g σ) :=
  fun _ _ _ _ h hr => ⟨hA _ _ _ _ h.1 hr, hB _ _ _ _ h.2 hr⟩

/-- A conjunction whose second part is stable given the first. -/
theorem Stable.and_of (hA : Stable Rl A)
    (hB : ∀ g σ g' γ', A g σ → B g σ → Rl g σ.glob g' γ' → B g' (σ.withGlob γ')) :
    Stable Rl (fun g σ => A g σ ∧ B g σ) :=
  fun _ _ _ _ ⟨ha, hb⟩ hr => ⟨hA _ _ _ _ ha hr, hB _ _ _ _ ha hb hr⟩

theorem Stable.or (hA : Stable Rl A) (hB : Stable Rl B) :
    Stable Rl (fun g σ => A g σ ∨ B g σ) :=
  fun _ _ _ _ h hr => h.elim (fun h => .inl (hA _ _ _ _ h hr)) (fun h => .inr (hB _ _ _ _ h hr))

theorem Stable.exists {α : Sort _} {A : α → GAssn Gh} (h : ∀ a, Stable Rl (A a)) :
    Stable Rl (fun g σ => ∃ a, A a g σ) :=
  fun _ _ _ _ ⟨a, ha⟩ hr => ⟨a, h a _ _ _ _ ha hr⟩

theorem Stable.forall {α : Sort _} {A : α → GAssn Gh} (h : ∀ a, Stable Rl (A a)) :
    Stable Rl (fun g σ => ∀ a, A a g σ) :=
  fun _ _ _ _ ha hr a => h a _ _ _ _ (ha a) hr

/-- What reads only the thread's locals is stable under anything. -/
theorem Stable.loc {p : (Var → Int) → Prop} : Stable Rl (fun (_ : Gh) σ => p σ.loc) :=
  fun _ _ _ _ h _ => h

/-- A fact about locals, conjoined to a stable assertion. -/
theorem Stable.loc_and {p : (Var → Int) → Prop} (hB : Stable Rl B) :
    Stable Rl (fun g σ => p σ.loc ∧ B g σ) :=
  Stable.loc.and hB

/-- An implication from a fact about locals keeps a stable conclusion. -/
theorem Stable.imp_loc {p : (Var → Int) → Prop} (hB : Stable Rl B) :
    Stable Rl (fun g σ => p σ.loc → B g σ) :=
  fun _ _ _ _ h hr hp => hB _ _ _ _ (h hp) hr

/-- A fact about a ghost part the rely keeps is stable. -/
theorem Stable.of_ghostSame {β : Type} {f : Gh → β} {p : β → Prop}
    (h : Rl ≤ Act.ghostSame f) : Stable Rl (fun g _ => p (f g)) := by
  intro g σ g' γ' hp hr
  have : f g' = f g := h _ _ _ _ hr
  simp only [this]; exact hp

/-- A fact about the ghost and the shared state that every rely step ends
    in is stable. -/
theorem Stable.of_ends {I : Gh → GlobalState → Prop} (h : Rl ≤ Act.ends I) :
    Stable Rl (fun g σ => I g σ.glob) :=
  fun _ _ _ _ _ hr => h _ _ _ _ hr

/-- A fact about the ghost and the shared state that the rely keeps is
    stable. -/
theorem Stable.of_preserves {I : Gh → GlobalState → Prop} (h : Rl ≤ Act.preserves I) :
    Stable Rl (fun g σ => I g σ.glob) :=
  fun _ _ _ _ hA hr => h _ _ _ _ hr hA

/-- **Stability with the invariant folded.**  `A` implies `I` on the
    shared state, which the rely keeps; then `A` is stable if it survives
    each rely step given `I` after it. -/
theorem Stable.of_inv {I : Gh → GlobalState → Prop} (hRl : Rl ≤ Act.preserves I)
    (hAI : ∀ g σ, A g σ → I g σ.glob)
    (h : ∀ g σ g' γ', A g σ → Rl g σ.glob g' γ' → I g' γ' → A g' (σ.withGlob γ')) :
    Stable Rl A :=
  fun g σ g' γ' hA hr => h g σ g' γ' hA hr (hRl _ _ _ _ hr (hAI g σ hA))

/-- **Per pair**: stable under the others' guarantees if stable under each
    other thread's guarantee. -/
theorem Stable.of_others {ι : Type} {Gs : ι → Act Gh} {i : ι}
    (h : ∀ j, j ≠ i → Stable (Gs j) A) : Stable (Act.others Gs i) A :=
  fun _ _ _ _ hA ⟨j, hj, hr⟩ => h j hj _ _ _ _ hA hr

end LHL.Conc.RG
