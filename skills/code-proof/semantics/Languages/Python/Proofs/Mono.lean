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

public import Python.Semantics.Interp

/-!
# Fuel monotonicity for the Python interpreter

A computation that finishes without running out of fuel gives the same result
and final state with more fuel. Proved for every fuel-indexed function of the
interpreter (`eval`, `evalOpt`, `evalList`, `callFunc`, `assignTo`,
`assignList`, `exec`, `execList`, and the helpers `eqv`, `lt`, `le`, `evalCmp`,
`minOf`, `builtin`), for `deref`, and finally for `Py.run` with any larger fuel
(`run_mono_le`). Same technique as the C++ proof in `Proofs/Mono.lean`: a
refinement relation `Le` with combinators for bind, try/catch and `if`, and one
induction on fuel proving all mutual functions at once.
-/

@[expose] public section

namespace Py.Proofs
open Py

/-- Run a computation from a state. -/
def runM {α} (x : M α) (s : St) : Except Abrupt α × St := x.run.run s

/-- `x` finished without running out of fuel. -/
def Done {α} (r : Except Abrupt α × St) : Prop := r.1 ≠ .error .outOfFuel

/-- `y` refines `x`: wherever `x` finishes, `y` gives the same result and state. -/
def Le {α} (x y : M α) : Prop := ∀ s, Done (runM x s) → runM y s = runM x s

theorem runM_bind {α β} (x : M α) (f : α → M β) (s : St) :
    runM (x >>= f) s = match runM x s with
      | (.ok a, s') => runM (f a) s'
      | (.error e, s') => (.error e, s') := by
  simp only [runM, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, StateT.run,
    StateT.bind]
  rcases (x s) with ⟨r, s'⟩
  rcases r <;> rfl

theorem runM_tryCatch {α} (x : M α) (h : Abrupt → M α) (s : St) :
    runM (tryCatch x h) s = match runM x s with
      | (.ok a, s') => (.ok a, s')
      | (.error e, s') => runM (h e) s' := by
  simp only [runM, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.mk,
    ExceptT.run, StateT.run, bind, StateT.bind, pure]
  rcases (x s) with ⟨r, s'⟩
  rcases r <;> rfl

theorem Le.refl {α} (x : M α) : Le x x := fun _ _ => rfl

theorem Le.oof {α} (y : M α) : Le (throw .outOfFuel) y := by
  intro s h; exact absurd rfl h

theorem Le.trans {α} {x y z : M α} (h1 : Le x y) (h2 : Le y z) : Le x z := by
  intro s hd
  have := h1 s hd
  rw [h2 s (by rw [this]; exact hd), this]

theorem Le.bind {α β} {x x' : M α} {f f' : α → M β} (hx : Le x x') (hf : ∀ a, Le (f a) (f' a)) :
    Le (x >>= f) (x' >>= f') := by
  intro s h
  rw [runM_bind] at h
  rw [runM_bind, runM_bind]
  rcases hr : runM x s with ⟨r, s'⟩
  have hd : Done (runM x s) := by
    rw [hr]
    rcases r with e | a
    · intro he
      have he' : e = .outOfFuel := Except.error.inj he
      subst he'
      rw [hr] at h
      exact h rfl
    · simp [Done]
  rw [hx s hd, hr]
  rw [hr] at h
  rcases r with e | a
  · rfl
  · exact hf a s' h

theorem Le.tryCatch {α} {x x' : M α} {h : Abrupt → M α} (hx : Le x x')
    (hoof : ∀ s, runM (h .outOfFuel) s = (.error .outOfFuel, s)) :
    Le (tryCatch x h) (tryCatch x' h) := by
  intro s hd
  rw [runM_tryCatch] at hd
  rw [runM_tryCatch, runM_tryCatch]
  rcases hr : runM x s with ⟨r, s'⟩
  have hdx : Done (runM x s) := by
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
  rw [hx s hdx, hr]

theorem Le.ite {α} {c : Prop} [Decidable c] {a a' b b' : M α} (ha : Le a a') (hb : Le b b') :
    Le (if c then a else b) (if c then a' else b') := by
  split
  · exact ha
  · exact hb

/-! ## The fuel-taking helpers -/

theorem eqv_mono : ∀ n,
    (∀ a b, Le (eqv n a b) (eqv (n + 1) a b)) ∧
    (∀ xs ys, Le (eqv.eqvList n xs ys) (eqv.eqvList (n + 1) xs ys)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun a b => ?_, fun xs ys => ?_⟩
    · simp only [eqv]; exact Le.oof _
    · simp only [eqv.eqvList]; exact Le.oof _
  | succ n ih =>
    obtain ⟨he, hl⟩ := ih
    refine ⟨fun a b => ?_, fun xs ys => ?_⟩
    · simp only [eqv]
      repeat' (first
        | with_reducible exact Le.refl _
        | with_reducible apply hl
        | with_reducible refine Le.bind ?_ (fun _ => ?_)
        | with_reducible apply Le.ite
        | split)
    · cases xs <;> cases ys <;> simp only [eqv.eqvList] <;>
      repeat' (first
        | with_reducible exact Le.refl _
        | with_reducible apply hl
        | with_reducible apply he
        | with_reducible refine Le.bind ?_ (fun _ => ?_)
        | with_reducible apply Le.ite
        | split)

theorem lt_mono : ∀ n,
    (∀ a b, Le (lt n a b) (lt (n + 1) a b)) ∧
    (∀ xs ys, Le (lt.ltList n xs ys) (lt.ltList (n + 1) xs ys)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun a b => ?_, fun xs ys => ?_⟩
    · simp only [lt]; exact Le.oof _
    · simp only [lt.ltList]; exact Le.oof _
  | succ n ih =>
    obtain ⟨he, hl⟩ := ih
    refine ⟨fun a b => ?_, fun xs ys => ?_⟩
    · simp only [lt]
      repeat' (first
        | with_reducible exact Le.refl _
        | with_reducible apply hl
        | with_reducible refine Le.bind ?_ (fun _ => ?_)
        | with_reducible apply Le.ite
        | split)
    · cases xs <;> cases ys <;> simp only [lt.ltList] <;>
      repeat' (first
        | with_reducible exact Le.refl _
        | with_reducible apply hl
        | with_reducible apply he
        | with_reducible apply (eqv_mono _).1
        | with_reducible refine Le.bind ?_ (fun _ => ?_)
        | with_reducible apply Le.ite
        | split)

theorem leList_mono : ∀ n xs ys, Le (le.leList n xs ys) (le.leList (n + 1) xs ys) := by
  intro n
  induction n with
  | zero => intro xs ys; simp only [le.leList]; exact Le.oof _
  | succ n ih =>
    intro xs ys
    cases xs <;> cases ys <;> simp only [le.leList] <;>
      repeat' (first
        | with_reducible exact Le.refl _
        | with_reducible apply ih
        | with_reducible apply (eqv_mono _).1
        | with_reducible apply (lt_mono _).1
        | with_reducible refine Le.bind ?_ (fun _ => ?_)
        | with_reducible apply Le.ite
        | split)

theorem le_mono (n : Nat) (a b : Val) : Le (le n a b) (le (n + 1) a b) := by
  simp only [le]
  repeat' (first
    | with_reducible exact Le.refl _
    | with_reducible apply leList_mono
    | with_reducible refine Le.bind ?_ (fun _ => ?_)
    | with_reducible apply Le.ite
    | split)

theorem evalCmp_mono (n : Nat) (op : CmpOp) (a b : Val) :
    Le (evalCmp n op a b) (evalCmp (n + 1) op a b) := by
  cases op <;> simp only [evalCmp] <;>
  repeat' (first
    | with_reducible exact Le.refl _
    | with_reducible apply le_mono
    | with_reducible apply (eqv_mono _).1
    | with_reducible apply (lt_mono _).1
    | with_reducible refine Le.bind ?_ (fun _ => ?_))

theorem minOf_mono (n : Nat) : ∀ m xs, Le (minOf n m xs) (minOf (n + 1) m xs) := by
  intro m xs
  induction xs generalizing m with
  | nil => simp only [minOf]; exact Le.refl _
  | cons x xs ih =>
    simp only [minOf]
    exact Le.bind ((lt_mono _).1 _ _) fun _ => Le.ite (ih _) (ih _)

theorem builtin_mono (n : Nat) (f : String) (vs : List Val) :
    Le (builtin n f vs) (builtin (n + 1) f vs) := by
  unfold builtin
  repeat' (first
    | with_reducible exact Le.refl _
    | with_reducible apply minOf_mono
    | with_reducible refine Le.bind ?_ (fun _ => ?_)
    | split)

/-! ## The interpreter -/

theorem mono (P : Program) : ∀ n,
    (∀ e, Le (eval P n e) (eval P (n + 1) e)) ∧
    (∀ e, Le (evalOpt P n e) (evalOpt P (n + 1) e)) ∧
    (∀ es, Le (evalList P n es) (evalList P (n + 1) es)) ∧
    (∀ f vs, Le (callFunc P n f vs) (callFunc P (n + 1) f vs)) ∧
    (∀ t v, Le (assignTo P n t v) (assignTo P (n + 1) t v)) ∧
    (∀ ts vs, Le (assignList P n ts vs) (assignList P (n + 1) ts vs)) ∧
    (∀ s, Le (exec P n s) (exec P (n + 1) s)) ∧
    (∀ ss, Le (execList P n ss) (execList P (n + 1) ss)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros
    · rw [eval]; exact Le.oof _
    · rw [evalOpt]; exact Le.oof _
    · rw [evalList]; exact Le.oof _
    · rw [callFunc]; exact Le.oof _
    · rw [assignTo]; exact Le.oof _
    · rw [assignList]; exact Le.oof _
    · rw [exec]; exact Le.oof _
    · rw [execList]; exact Le.oof _
  | succ n ih =>
    obtain ⟨he, ho, hes, hf, ht, hts, hx, hxs⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      cases e <;> (try simp only [eval]) <;>
        repeat' (first
          | with_reducible exact Le.refl _
          | with_reducible apply he
          | with_reducible apply ho
          | with_reducible apply hes
          | with_reducible apply hf
          | with_reducible apply evalCmp_mono
          | with_reducible apply builtin_mono
          | with_reducible refine Le.bind ?_ (fun _ => ?_)
          | apply Le.ite)
    · intro e
      cases e <;> (try simp only [evalOpt]) <;>
        repeat' (first
          | with_reducible exact Le.refl _
          | with_reducible apply he
          | refine Le.bind ?_ (fun _ => ?_))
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
        | with_reducible refine Le.tryCatch ?_ (fun _ => rfl)
        | with_reducible apply Le.ite
        | split)
    · intro t v
      cases t <;> (try simp only [assignTo]) <;>
        repeat' (first
          | with_reducible exact Le.refl _
          | with_reducible apply hts
          | with_reducible refine Le.bind ?_ (fun _ => ?_)
          | with_reducible apply Le.ite
          | split)
    · intro ts vs
      cases ts <;> cases vs <;> (try simp only [assignList]) <;>
        repeat' (first
          | with_reducible exact Le.refl _
          | with_reducible apply ht
          | with_reducible apply hts
          | refine Le.bind ?_ (fun _ => ?_))
    · intro st
      cases st
      case ret oe => cases oe <;> rw [exec, exec] <;>
          repeat' (first
            | with_reducible exact Le.refl _
            | with_reducible apply he
            | refine Le.bind ?_ (fun _ => ?_))
      all_goals (try rw [exec, exec]) <;>
        repeat' (first
          | with_reducible exact Le.refl _
          | with_reducible apply he
          | with_reducible apply hes
          | with_reducible apply ht
          | with_reducible apply hx
          | with_reducible apply hxs
          | with_reducible refine Le.bind ?_ (fun _ => ?_)
          | with_reducible refine Le.tryCatch ?_ (fun _ => rfl)
          | with_reducible apply Le.ite
          | split)
    · intro ss
      cases ss <;> (try simp only [execList]) <;>
        repeat' (first
          | with_reducible exact Le.refl _
          | with_reducible apply hx
          | with_reducible apply hxs
          | refine Le.bind ?_ (fun _ => ?_))

/-- Fuel monotonicity for any larger fuel. -/
theorem callFunc_mono (P : Program) (f : String) (vs : List Val) {n m : Nat} (h : n ≤ m) :
    Le (callFunc P n f vs) (callFunc P m f vs) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  induction k with
  | zero => exact Le.refl _
  | succ k ih => exact Le.trans (ih (by omega)) ((mono P (n + k)).2.2.2.1 f vs)

/-- Many steps: a finished run gives the same result with any more fuel. -/
theorem callFunc_mono_le (P : Program) {n m : Nat} (h : n ≤ m) (f : String) (vs : List Val) (s : St)
    (hd : Done (runM (callFunc P n f vs) s)) :
    runM (callFunc P m f vs) s = runM (callFunc P n f vs) s :=
  callFunc_mono P f vs h s hd

/-! ## `deref` and `run` -/

theorem mapM_mono {α β} {f g : α → Option β} (h : ∀ x y, f x = some y → g x = some y) :
    ∀ (xs : List α) ys, xs.mapM f = some ys → xs.mapM g = some ys := by
  intro xs
  induction xs with
  | nil => intro ys hy; simpa using hy
  | cons x xs ih =>
    intro ys hy
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hy ⊢
    obtain ⟨y, hfy, zs, hzs, rfl⟩ := hy
    exact ⟨y, h x y hfy, zs, ih zs hzs, rfl⟩

theorem deref_mono (hp : Heap) : ∀ n v o, deref hp n v = some o → deref hp (n + 1) v = some o := by
  intro n
  induction n with
  | zero => intro v o h; simp [deref] at h
  | succ n ih =>
    intro v o h
    cases v with
    | tuple vs =>
      simp only [deref, Option.map_eq_some_iff] at h ⊢
      obtain ⟨os, hos, rfl⟩ := h
      exact ⟨os, mapM_mono ih vs os hos, rfl⟩
    | list a =>
      simp only [deref, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      obtain ⟨vs, hvs, os, hos, rfl⟩ := h
      exact ⟨vs, hvs, os, mapM_mono ih vs os hos, rfl⟩
    | _ => simpa [deref] using h

theorem deref_mono_le (hp : Heap) {n m : Nat} (hnm : n ≤ m) (v : Val) (o : Obj)
    (h : deref hp n v = some o) : deref hp m v = some o := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  induction k with
  | zero => exact h
  | succ k ih => exact deref_mono hp _ v o (ih (by omega))

/-- The same for `Py.run` (which converts `Obj` args with `Obj.toVals`, runs
`callFunc`, then `deref`s the result with the same fuel). -/
theorem run_mono_le (P : Program) {n m : Nat} (h : n ≤ m) (f : String) (args : List Obj)
    (hd : Py.run P n f args ≠ .error .outOfFuel) : Py.run P m f args = Py.run P n f args := by
  have key : ∀ k, ((do callFunc P k f (← Obj.toVals args)) : M Val).run.run {} =
      runM (Obj.toVals args >>= fun vs => callFunc P k f vs) {} := fun _ => rfl
  have hle : Le (Obj.toVals args >>= fun vs => callFunc P n f vs)
      (Obj.toVals args >>= fun vs => callFunc P m f vs) :=
    Le.bind (Le.refl _) fun vs => callFunc_mono P f vs h
  unfold Py.run at hd ⊢
  rw [key, key]
  rw [key] at hd
  rcases hr : runM (Obj.toVals args >>= fun vs => callFunc P n f vs) {} with ⟨r, s⟩
  rw [hr] at hd
  have hdone : Done (runM (Obj.toVals args >>= fun vs => callFunc P n f vs) {}) := by
    rw [hr]
    rcases r with e | v
    · intro he
      have : e = .outOfFuel := Except.error.inj he
      subst this; exact hd rfl
    · simp [Done]
  rw [hle {} hdone, hr]
  rcases r with e | v
  · rfl
  · simp only at hd ⊢
    cases hdv : deref s.heap n v with
    | none => rw [hdv] at hd; exact absurd rfl hd
    | some o => rw [deref_mono_le s.heap h v o hdv]

end Py.Proofs
