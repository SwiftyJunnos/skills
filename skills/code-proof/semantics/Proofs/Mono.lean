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

module

public import Proofs.Sym

/-! Fuel monotonicity: a computation that finishes without running out of fuel
gives the same result with more fuel. Partial-correctness proofs ("whenever the
function returns, ...") use it to apply total-correctness callee specs. -/

@[expose] public section

namespace Proofs
open Cxx

/-- `x` finished without running out of fuel. -/
def Done {α} (r : Except Abrupt α × St) : Prop := r.1 ≠ .error .outOfFuel

/-- `y` refines `x`: wherever `x` finishes, `y` gives the same result. -/
def Le {α} (x y : M α) : Prop := ∀ o s, Done (runM x o s) → runM y o s = runM x o s

theorem Le.refl {α} (x : M α) : Le x x := fun _ _ _ => rfl

theorem Le.oof {α} (y : M α) : Le (throw .outOfFuel) y := by
  intro o s h; exact absurd rfl h

theorem Le.bind {α β} {x x' : M α} {f f' : α → M β} (hx : Le x x') (hf : ∀ a, Le (f a) (f' a)) :
    Le (x >>= f) (x' >>= f') := by
  intro o s h
  rw [runM_bind'] at h
  rw [runM_bind', runM_bind']
  rcases hr : runM x o s with ⟨r, s'⟩
  have hd : Done (runM x o s) := by
    rw [hr]
    rcases r with e | a
    · intro he
      have he' : e = .outOfFuel := Except.error.inj he
      subst he'
      rw [hr] at h
      exact h rfl
    · simp [Done]
  rw [hx o s hd, hr]
  rw [hr] at h
  rcases r with e | a
  · rfl
  · exact hf a o s' h

theorem Le.tryCatch {α} {x x' : M α} {h : Abrupt → M α} (hx : Le x x')
    (hoof : ∀ o s, runM (h .outOfFuel) o s = (.error .outOfFuel, s)) :
    Le (tryCatch x h) (tryCatch x' h) := by
  intro o s hd
  rw [runM_tryCatch] at hd
  rw [runM_tryCatch, runM_tryCatch]
  rcases hr : runM x o s with ⟨r, s'⟩
  have hdx : Done (runM x o s) := by
    rw [hr]
    rcases r with e | a
    · intro he
      have he' : e = .outOfFuel := Except.error.inj he
      subst he'
      rw [hr] at hd
      simp only at hd
      rw [hoof] at hd
      exact hd rfl
    · simp [Done]
  rw [hx o s hdx, hr]

/-- `Le.tryCatch` with handlers that are themselves refined (`catch (...)`). -/
theorem Le.tryCatch2 {α} {x x' : M α} {h h' : Abrupt → M α} (hx : Le x x') (hh : ∀ e, Le (h e) (h' e))
    (hoof : ∀ o s, runM (h .outOfFuel) o s = (.error .outOfFuel, s)) :
    Le (MonadExcept.tryCatch x h) (MonadExcept.tryCatch x' h') := by
  intro o s hd
  rw [runM_tryCatch] at hd
  rw [runM_tryCatch, runM_tryCatch]
  rcases hr : runM x o s with ⟨r, s'⟩
  have hdx : Done (runM x o s) := by
    rw [hr]
    rcases r with e | a
    · intro he
      have he' : e = .outOfFuel := Except.error.inj he
      subst he'
      rw [hr] at hd
      simp only at hd
      rw [hoof] at hd
      exact hd rfl
    · simp [Done]
  rw [hx o s hdx, hr]
  rw [hr] at hd
  rcases r with e | a
  · simp only at hd ⊢
    exact hh e o s' hd
  · rfl

theorem Le.ite {α} {c : Prop} [Decidable c] {a a' b b' : M α} (ha : Le a a') (hb : Le b b') :
    Le (if c then a else b) (if c then a' else b') := by
  split
  · exact ha
  · exact hb

theorem permute_mono {α} (n : Nat) : ∀ (xs : List α), Le (permute n xs) (permute (n + 1) xs) := by
  induction n with
  | zero => intro xs; simp only [permute]; exact Le.oof _
  | succ n ih =>
    intro xs
    cases xs with
    | nil => simp only [permute]; exact Le.refl _
    | cons x xs =>
      simp only [permute]
      exact Le.bind (Le.refl _) fun i => Le.bind (ih _) fun _ => Le.refl _

theorem elements_mono (n : Nat) (v : Val) : Le (elements n v) (elements (n + 1) v) := by
  cases v <;> (try simp only [elements]) <;> first | exact Le.refl _ | exact permute_mono n _

theorem mono (P : Program) (L : Lib) : ∀ n,
    (∀ e, Le (eval P L n e) (eval P L (n + 1) e)) ∧
    (∀ es, Le (evalList P L n es) (evalList P L (n + 1) es)) ∧
    (∀ f vs, Le (callFunc P L n f vs) (callFunc P L (n + 1) f vs)) ∧
    (∀ p, Le (readPlace P L n p) (readPlace P L (n + 1) p)) ∧
    (∀ p v, Le (writePlace P L n p v) (writePlace P L (n + 1) p v)) ∧
    (∀ s, Le (exec P L n s) (exec P L (n + 1) s)) ∧
    (∀ ss, Le (execList P L n ss) (execList P L (n + 1) ss)) ∧
    (∀ x vs b, Le (forEachLoop P L n x vs b) (forEachLoop P L (n + 1) x vs b)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      first
      | (simp only [eval]; exact Le.oof _)
      | (simp only [evalList]; exact Le.oof _)
      | (simp only [callFunc]; exact Le.oof _)
      | (simp only [readPlace]; exact Le.oof _)
      | (simp only [writePlace]; exact Le.oof _)
      | (simp only [exec]; exact Le.oof _)
      | (simp only [execList]; exact Le.oof _)
      | (simp only [forEachLoop]; exact Le.oof _)
  | succ n ih =>
    obtain ⟨he, hes, hf, hr, hw, hx, hxs, hfe⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      cases e <;> (try simp only [eval]) <;>
        repeat' (first
          | with_reducible exact Le.refl _
          | with_reducible apply he
          | with_reducible apply hes
          | with_reducible apply hf
          | with_reducible refine Le.bind ?_ (fun _ => ?_)
          | apply Le.ite)
    · intro es
      cases es <;> (try simp only [evalList]) <;>
        repeat' (first
          | with_reducible exact Le.refl _
          | with_reducible apply he
          | with_reducible apply hes
          | refine Le.bind ?_ (fun _ => ?_))
    · intro f vs
      simp only [callFunc]
      repeat' (first
        | with_reducible exact Le.refl _
        | with_reducible apply hx
        | with_reducible refine Le.bind ?_ (fun _ => ?_)
        | with_reducible refine Le.tryCatch ?_ (fun _ _ => rfl)
        | with_reducible apply Le.ite
        | split)
    · intro p
      cases p <;> (try simp only [readPlace]) <;>
        repeat' (first
          | with_reducible exact Le.refl _
          | with_reducible apply he
          | with_reducible apply hr
          | refine Le.bind ?_ (fun _ => ?_))
    · intro p v
      cases p <;> (try simp only [writePlace]) <;>
        repeat' (first
          | with_reducible exact Le.refl _
          | with_reducible apply he
          | with_reducible apply hr
          | with_reducible apply hw
          | with_reducible refine Le.bind ?_ (fun _ => ?_)
          | with_reducible apply Le.ite
          | split)
    · intro st
      cases st
      case ret oe => cases oe <;> rw [exec, exec] <;>
          repeat' (first
            | with_reducible exact Le.refl _
            | with_reducible apply he
            | with_reducible apply hes
            | with_reducible apply hr
            | with_reducible apply hw
            | with_reducible apply hx
            | with_reducible apply hxs
            | with_reducible apply hfe
            | with_reducible apply elements_mono
            | with_reducible refine Le.bind ?_ (fun _ => ?_)
            | with_reducible refine Le.tryCatch ?_ (fun _ _ => rfl)
            | with_reducible apply Le.ite
            | split)
      all_goals (try rw [exec, exec]) <;>
        repeat' (first
          | with_reducible exact Le.refl _
          | with_reducible apply he
          | with_reducible apply hes
          | with_reducible apply hr
          | with_reducible apply hw
          | with_reducible apply hx
          | with_reducible apply hxs
          | with_reducible apply hfe
          | with_reducible apply elements_mono
          | with_reducible refine Le.bind ?_ (fun _ => ?_)
          | with_reducible refine Le.tryCatch ?_ (fun _ _ => rfl)
          | with_reducible refine Le.tryCatch2 ?_ (fun e => ?_) (fun _ _ => rfl)
          | with_reducible apply Le.ite
          | split)
    · intro ss
      cases ss <;> (try simp only [execList]) <;>
        repeat' (first
          | with_reducible exact Le.refl _
          | with_reducible apply hx
          | with_reducible apply hxs
          | refine Le.bind ?_ (fun _ => ?_))
    · intro x vs b
      cases vs <;> (try rw [forEachLoop, forEachLoop]) <;>
        repeat' (first
          | with_reducible exact Le.refl _
          | with_reducible apply hx
          | with_reducible apply hfe
          | with_reducible refine Le.bind ?_ (fun _ => ?_)
          | with_reducible refine Le.tryCatch ?_ (fun _ _ => rfl)
          | with_reducible apply Le.ite
          | split)


theorem Le.trans {α} {x y z : M α} (h1 : Le x y) (h2 : Le y z) : Le x z := by
  intro o s hd
  have := h1 o s hd
  rw [h2 o s (by rw [this]; exact hd), this]

/-- Fuel monotonicity for any larger fuel. -/
theorem callFunc_mono (P : Program) (L : Lib) (f : String) (vs : List Val) {n m : Nat} (h : n ≤ m) :
    Le (callFunc P L n f vs) (callFunc P L m f vs) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  induction k with
  | zero => exact Le.refl _
  | succ k ih => exact Le.trans (ih (by omega)) ((mono P L (n + k)).2.2.1 f vs)

theorem exec_mono (P : Program) (L : Lib) (st : Stmt) {n m : Nat} (h : n ≤ m) :
    Le (exec P L n st) (exec P L m st) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  induction k with
  | zero => exact Le.refl _
  | succ k ih => exact Le.trans (ih (by omega)) ((mono P L (n + k)).2.2.2.2.2.1 st)

/-- Two runs of a call that both finish agree, whatever their fuel: a
total-correctness spec at one fuel fixes the result of every run that returns. -/
theorem callFunc_agree (P : Program) (L : Lib) (f : String) (vs : List Val) (n m : Nat) (o : Nat → Nat)
    (s : St) (hn : Done (runM (callFunc P L n f vs) o s)) (hm : Done (runM (callFunc P L m f vs) o s)) :
    runM (callFunc P L n f vs) o s = runM (callFunc P L m f vs) o s := by
  rcases Nat.le_total n m with h | h
  · exact (callFunc_mono P L f vs h o s hn).symm
  · exact callFunc_mono P L f vs h o s hm

/-! Partial-correctness loop rules: if the loop finishes, a state invariant holds. -/

/-- A body outcome after which the loop goes on or ends normally. -/
def Normal (r : Except Abrupt Unit) : Prop := r = .ok () ∨ r = .error .brk ∨ r = .error .cont

theorem forEachLoop_partial {P : Program} {L : Lib} {x : Nat} {b : Stmt} {o : Nat → Nat} (Inv : St → Prop)
    (hbody : ∀ n v s r s', Inv s →
      runM (exec P L n b) o { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }
        = (r, s') → Normal r → Inv s') :
    ∀ n vs s s', Inv s → runM (forEachLoop P L n x vs b) o s = (.ok (), s') → Inv s' := by
  intro n
  induction n with
  | zero => intro vs s s' _ h; simp [forEachLoop, runM_throw] at h
  | succ n ih =>
    intro vs s s' hs h
    cases vs with
    | nil => simp [forEachLoop, runM_pure] at h; rw [← h]; exact hs
    | cons v vs =>
      simp only [forEachLoop, runM_bind, runM_setLocal, runM_tryCatch] at h
      rcases hr : runM (exec P L n b) o
          { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x } with ⟨r, s₁⟩
      rw [hr] at h
      rcases r with a | u
      · cases a <;> simp [runM_pure, runM_throw] at h
        · rw [← h]; exact hbody n v s _ s₁ hs hr (Or.inr (Or.inl rfl))
        · exact ih vs s₁ s' (hbody n v s _ s₁ hs hr (Or.inr (Or.inr rfl))) h
      · simp [runM_pure, runM_bind] at h
        exact ih vs s₁ s' (hbody n v s _ s₁ hs hr (Or.inl rfl)) h

theorem loop_partial {P : Program} {L : Lib} {c : Expr} {b st : Stmt} {o : Nat → Nat} (Inv : St → Prop)
    (hc : ∀ n s v s', Inv s → runM (eval P L n c) o s = (.ok v, s') → Inv s')
    (hbody : ∀ n s r s', Inv s → runM (exec P L n b) o s = (r, s') → Normal r → Inv s')
    (hstep : ∀ n s s', Inv s → runM (exec P L n st) o s = (.ok (), s') → Inv s') :
    ∀ n s s', Inv s → runM (exec P L n (.loop c b st)) o s = (.ok (), s') → Inv s' := by
  intro n
  induction n with
  | zero => intro s s' _ h; simp [exec, runM_throw] at h
  | succ n ih =>
    intro s s' hs h
    rw [exec] at h
    simp only [runM_bind] at h
    rcases hce : runM (eval P L n c) o s with ⟨rc, s₁⟩
    rw [hce] at h
    rcases rc with e | v
    · simp at h
    have hs₁ := hc n s v s₁ hs hce
    simp only at h
    rcases hb : runM (asBool v) o s₁ with ⟨rb, s₂⟩
    rw [hb] at h
    rcases rb with e | bv
    · simp at h
    have hs₂ : s₂ = s₁ := by cases v <;> simp [asBool, runM_pure, runM_throw] at hb <;> exact hb.2.symm
    subst hs₂
    cases bv
    · simp [runM_pure] at h; rw [← h]; exact hs₁
    · simp only [ite_true, runM_tryCatch, runM_bind] at h
      rcases hbr : runM (exec P L n b) o s₂ with ⟨rr, s₃⟩
      rw [hbr] at h
      rcases rr with a | u
      · cases a <;> simp [runM_pure, runM_throw, runM_bind] at h
        · rw [← h]; exact hbody n s₂ _ s₃ hs₁ hbr (Or.inr (Or.inl rfl))
        · rcases hsr : runM (exec P L n st) o s₃ with ⟨rs, s₄⟩
          rw [hsr] at h
          rcases rs with e | u
          · simp at h
          · simp at h
            exact ih s₄ s' (hstep n s₃ s₄ (hbody n s₂ _ s₃ hs₁ hbr (Or.inr (Or.inr rfl))) hsr) h
      · simp [runM_pure, runM_bind] at h
        rcases hsr : runM (exec P L n st) o s₃ with ⟨rs, s₄⟩
        rw [hsr] at h
        rcases rs with e | u
        · simp at h
        · simp at h
          exact ih s₄ s' (hstep n s₃ s₄ (hbody n s₂ _ s₃ hs₁ hbr (Or.inl rfl)) hsr) h

end Proofs
