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

public import Proofs.Effects
public import Mathlib.Data.List.Basic

/-! Absence of undefined behaviour and of `stuck`: runs that never end in `ub`
or `stuck`, at any fuel. General tools (`NoUB`, callees with total specs,
statements and expressions whose run is known at some fuel, combinators,
`forEachLoop_noUB`, `callFunc_noUB`). -/

@[expose] public section

namespace Proofs
open Cxx

/-- Neither undefined behaviour nor `stuck`: the outcomes fault-avoiding partial
correctness excludes (`exn`, a `throw`, and `fault`, an `abort`, are allowed). -/
def NoUB {α} (r : Except Abrupt α) : Prop := ∀ msg, r ≠ .error (.ub msg) ∧ r ≠ .error (.stuck msg)

theorem NoUB.ok {α} (a : α) : NoUB (.ok a : Except Abrupt α) := fun _ => ⟨by simp, by simp⟩
theorem NoUB.fault {α} (m : String) : NoUB (.error (.fault m) : Except Abrupt α) := fun _ => ⟨by simp, by simp⟩
theorem NoUB.exn {α} (m : String) : NoUB (.error (.exn m) : Except Abrupt α) := fun _ => ⟨by simp, by simp⟩
theorem NoUB.oof {α} : NoUB (.error .outOfFuel : Except Abrupt α) := fun _ => ⟨by simp, by simp⟩
theorem NoUB.ret {α} (v : Val) : NoUB (.error (.ret v) : Except Abrupt α) := fun _ => ⟨by simp, by simp⟩

theorem NoUB.error_cast {α β} {e : Abrupt} (h : NoUB (.error e : Except Abrupt α)) :
    NoUB (.error e : Except Abrupt β) := by
  intro msg
  obtain ⟨h1, h2⟩ := h msg
  exact ⟨fun h' => h1 (by rw [Except.error.inj h']), fun h' => h2 (by rw [Except.error.inj h'])⟩

/-- A callee with a total spec: at every fuel, the spec's result or out of fuel. -/
theorem callFunc_spec_or_oof {P : Program} {L : Lib} {f : String} {vs : List Val} {N n : Nat} {o : Nat → Nat}
    {st st' : St} {w : Val} (hspec : runM (callFunc P L N f vs) o st = (.ok w, st')) :
    runM (callFunc P L n f vs) o st = (.ok w, st') ∨ (runM (callFunc P L n f vs) o st).1 = .error .outOfFuel := by
  by_cases hd : Done (runM (callFunc P L n f vs) o st)
  · left
    rw [callFunc_agree P L f vs n N o st hd (by rw [hspec]; simp [Done]), hspec]
  · right; simpa [Done] using hd

/-- So such a call never ends in undefined behaviour or `stuck`. -/
theorem callFunc_noUB_of_spec {P : Program} {L : Lib} {f : String} {vs : List Val} {N n : Nat} {o : Nat → Nat}
    {st st' : St} {w : Val} (hspec : runM (callFunc P L N f vs) o st = (.ok w, st')) :
    NoUB (runM (callFunc P L n f vs) o st).1 := by
  rcases callFunc_spec_or_oof (n := n) hspec with h | h
  · rw [h]; exact NoUB.ok w
  · rw [h]; exact NoUB.oof

/-- A statement whose run at some fuel is known and not `ub`/`stuck` is
not `ub`/`stuck` at any fuel: a run that finishes agrees with it. -/
theorem exec_noUB_of_run {P : Program} {L : Lib} {st : Stmt} {N n : Nat} {o : Nat → Nat} {s s₀ : St}
    {r₀ : Except Abrupt Unit} (hrun : runM (exec P L N st) o s = (r₀, s₀)) (hd : Done (r₀, s₀)) (hr : NoUB r₀) :
    NoUB (runM (exec P L n st) o s).1 := by
  by_cases hdn : Done (runM (exec P L n st) o s)
  · rw [exec_agree P L st n N o s hdn (by rw [hrun]; exact hd), hrun]; exact hr
  · have : (runM (exec P L n st) o s).1 = .error .outOfFuel := by simpa [Done] using hdn
    rw [this]; exact NoUB.oof

/-- A range-`for` over (a sublist of) `vs₀` whose iterations never end in
`ub`/`stuck` and keep `Inv` when they end normally never ends in `ub`/`stuck`. -/
theorem forEachLoop_noUB {P : Program} {L : Lib} {x : Nat} {b : Stmt} {o : Nat → Nat}
    (Inv : St → Prop) (vs₀ : List Val)
    (hbody : ∀ n v s, v ∈ vs₀ → Inv s →
      NoUB (runM (exec P L n b) o { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }).1 ∧
      ∀ r s', runM (exec P L n b) o { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }
        = (r, s') → Normal r → Inv s') :
    ∀ n vs s, (∀ v ∈ vs, v ∈ vs₀) → Inv s → NoUB (runM (forEachLoop P L n x vs b) o s).1 := by
  intro n
  induction n with
  | zero => intro vs s _ _; simp [forEachLoop, runM_throw]; exact NoUB.oof
  | succ n ih =>
    intro vs s hsub hs
    cases vs with
    | nil => simp [forEachLoop, runM_pure]; exact NoUB.ok ()
    | cons v vs =>
      have hv : v ∈ vs₀ := hsub v (by simp)
      have hsub' : ∀ w ∈ vs, w ∈ vs₀ := fun w hw => hsub w (by simp [hw])
      obtain ⟨hnb, hinv⟩ := hbody n v s hv hs
      simp only [forEachLoop, runM_bind, runM_setLocal, runM_tryCatch]
      rcases hr : runM (exec P L n b) o
          { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x } with ⟨r₁, s₁⟩
      rw [hr] at hnb
      rcases r₁ with a | u
      · cases a <;> simp [runM_pure, runM_throw]
        all_goals first
          | exact NoUB.ok ()
          | exact ih vs s₁ hsub' (hinv _ s₁ hr (Or.inr (Or.inr rfl)))
          | exact hnb
      · simp [runM_pure]
        exact ih vs s₁ hsub' (hinv _ s₁ hr (Or.inl rfl))

theorem eval_mono (P : Program) (L : Lib) (e : Expr) {n m : Nat} (h : n ≤ m) :
    Le (eval P L n e) (eval P L m e) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  clear h
  induction k with
  | zero => exact Le.refl _
  | succ k ih => exact Le.trans ih ((mono P L (n + k)).1 e)

/-- An expression whose evaluation at some fuel is known and not `ub`/`stuck` is
not `ub`/`stuck` at any fuel. -/
theorem eval_noUB_of_run {P : Program} {L : Lib} {e : Expr} {N n : Nat} {o : Nat → Nat} {s s₀ : St}
    {r₀ : Except Abrupt Val} (hrun : runM (eval P L N e) o s = (r₀, s₀)) (hd : Done (r₀, s₀)) (hr : NoUB r₀) :
    NoUB (runM (eval P L n e) o s).1 := by
  by_cases hdn : Done (runM (eval P L n e) o s)
  · rcases Nat.le_total n N with h | h
    · rw [← eval_mono P L e h o s hdn, hrun]; exact hr
    · rw [eval_mono P L e h o s (by rw [hrun]; exact hd), hrun]; exact hr
  · have : (runM (eval P L n e) o s).1 = .error .outOfFuel := by simpa [Done] using hdn
    rw [this]; exact NoUB.oof

theorem eval_agree (P : Program) (L : Lib) (e : Expr) (n m : Nat) (o : Nat → Nat) (s : St)
    (hn : Done (runM (eval P L n e) o s)) (hm : Done (runM (eval P L m e) o s)) :
    runM (eval P L n e) o s = runM (eval P L m e) o s := by
  rcases Nat.le_total n m with h | h
  · exact (eval_mono P L e h o s hn).symm
  · exact eval_mono P L e h o s hm

theorem andThen_noUB {α β} {r : Except Abrupt α × St} {k : α → St → Except Abrupt β × St} (hr : NoUB r.1)
    (hk : ∀ a s', r = (.ok a, s') → NoUB (k a s').1) : NoUB (andThen r k).1 := by
  rcases r with ⟨e | a, s'⟩
  · exact NoUB.error_cast hr
  · exact hk a s' rfl

theorem evalList_mono (P : Program) (L : Lib) (es : List Expr) {n m : Nat} (h : n ≤ m) :
    Le (evalList P L n es) (evalList P L m es) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  clear h
  induction k with
  | zero => exact Le.refl _
  | succ k ih => exact Le.trans ih ((mono P L (n + k)).2.1 es)

/-- A list evaluation known at some fuel: at every fuel, that result or out of fuel. -/
theorem evalList_known {P : Program} {L : Lib} {es : List Expr} {N n : Nat} {o : Nat → Nat} {s s₀ : St}
    {vs : List Val} (hrun : runM (evalList P L N es) o s = (.ok vs, s₀)) :
    runM (evalList P L n es) o s = (.ok vs, s₀) ∨ (runM (evalList P L n es) o s).1 = .error .outOfFuel := by
  by_cases hdn : Done (runM (evalList P L n es) o s)
  · left
    rcases Nat.le_total n N with h | h
    · rw [← evalList_mono P L es h o s hdn, hrun]
    · rw [evalList_mono P L es h o s (by rw [hrun]; simp [Done]), hrun]
  · right; simpa [Done] using hdn

section combinators
variable {P : Program} {L : Lib} {o : Nat → Nat}

theorem exec_block_noUB {ss : List Stmt} {n : Nat} {s : St}
    (h : ∀ m, n = m + 1 → NoUB (runM (execList P L m ss) o s).1) :
    NoUB (runM (exec P L n (.block ss)) o s).1 := by
  cases n with
  | zero => simp [exec, runM_throw]; exact NoUB.oof
  | succ m => rw [sym_block]; exact h m rfl

theorem execList_nil_noUB {n : Nat} {s : St} : NoUB (runM (execList P L n []) o s).1 := by
  cases n with
  | zero => simp [execList, runM_throw]; exact NoUB.oof
  | succ m => rw [sym_listNil]; exact NoUB.ok ()

theorem execList_cons_noUB {x : Stmt} {xs : List Stmt} {n : Nat} {s : St}
    (h : ∀ m, n = m + 1 → NoUB (runM (exec P L m x) o s).1 ∧
      ∀ s₁, runM (exec P L m x) o s = (.ok (), s₁) → NoUB (runM (execList P L m xs) o s₁).1) :
    NoUB (runM (execList P L n (x :: xs)) o s).1 := by
  cases n with
  | zero => simp [execList, runM_throw]; exact NoUB.oof
  | succ m =>
    rw [sym_listCons]
    obtain ⟨h1, h2⟩ := h m rfl
    exact andThen_noUB h1 (fun _ s₁ hs => h2 s₁ hs)

theorem exec_ite_noUB {c : Expr} {t e : Stmt} {n : Nat} {s : St}
    (h : ∀ m, n = m + 1 → NoUB (runM (eval P L m c) o s).1 ∧
      ∀ v s₁, runM (eval P L m c) o s = (.ok v, s₁) →
        ∃ b, v = .bool b ∧ NoUB (runM (exec P L m (if b then t else e)) o s₁).1) :
    NoUB (runM (exec P L n (.ite c t e)) o s).1 := by
  cases n with
  | zero => simp [exec, runM_throw]; exact NoUB.oof
  | succ m =>
    rw [sym_ite]
    obtain ⟨h1, h2⟩ := h m rfl
    refine andThen_noUB h1 (fun v s₁ hv => ?_)
    obtain ⟨b, rfl, hb⟩ := h2 v s₁ hv
    simp only [asBool, runM_pure, andThen]
    cases b <;> simpa using hb

end combinators

theorem permute_noUB {α} : ∀ (n : Nat) (xs : List α) (o : Nat → Nat) (s : St), NoUB (runM (permute n xs) o s).1 := by
  intro n
  induction n with
  | zero => intro xs o s; simp [permute, runM_throw]; exact NoUB.oof
  | succ n ih =>
    intro xs o s
    cases xs with
    | nil => simp [permute, runM_pure]; exact NoUB.ok _
    | cons x xs =>
      simp only [permute, runM_bind, runM_choose]
      rcases hr : runM (permute n ((x :: xs).eraseIdx (o s.tick % (x :: xs).length % (x :: xs).length))) o
          { s with tick := s.tick + 1 } with ⟨r, s₁⟩
      have := ih ((x :: xs).eraseIdx (o s.tick % (x :: xs).length % (x :: xs).length)) o { s with tick := s.tick + 1 }
      rw [hr] at this
      rcases r with e | rest
      · simpa using NoUB.error_cast this
      · simp [runM_pure]; exact NoUB.ok _

/-- A call never ends in `ub`/`stuck` when its body never does at any fuel and never
ends in `break`/`continue` (which the call would turn into `stuck`). -/
theorem callFunc_noUB {P : Program} {L : Lib} {f : String} {vs : List Val} {fn : Func}
    (hl : P.lookup f = some fn) (hlen : fn.params.length = vs.length)
    (hb : ∀ m o (s : St), NoUB (runM (exec P L m fn.body) o { s with locals := fn.params.zip vs, uninit := [] }).1)
    (hnb : ∀ m, NB (exec P L m fn.body)) : ∀ n o st, NoUB (runM (callFunc P L n f vs) o st).1 := by
  intro n o st
  cases n with
  | zero => simp [callFunc, runM_throw]; exact NoUB.oof
  | succ m =>
    simp only [callFunc, hl, hlen, bne_self_eq_false, Bool.false_eq_true, ite_false, runM_bind, runM_tryCatch,
      runM_get, runM_modify]
    rcases hr : runM (exec P L m fn.body) o { st with locals := fn.params.zip vs, uninit := [] } with ⟨r, s₁⟩
    have h1 := hb m o st
    have h2 := hnb m o { st with locals := fn.params.zip vs, uninit := [] }
    rw [hr] at h1 h2
    rcases r with e | u
    · cases e <;> simp [runM_pure, runM_throw]
      all_goals first
        | exact NoUB.ok _
        | exact absurd rfl h2.1
        | exact absurd rfl h2.2
        | exact NoUB.error_cast h1
    · simp [runM_pure]; exact NoUB.ok _

theorem ret_not_ok {P : Program} {L : Lib} {n : Nat} {o : Nat → Nat} {s s' : St} {e : Expr}
    (h : runM (exec P L n (.ret (some e))) o s = (.ok (), s')) : False := by
  cases n with
  | zero => simp [exec, runM_throw] at h
  | succ k =>
    rw [sym_retSome] at h
    rcases hv : runM (eval P L k e) o s with ⟨rv, _⟩
    rw [hv] at h
    rcases rv <;> simp [andThen] at h

end Proofs
