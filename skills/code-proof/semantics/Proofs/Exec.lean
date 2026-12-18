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

public import Core.Interp

/-! Construct lemmas: what running a construct does, on fully run
computations (`((m.run).run o) s`), proved from `Interp.lean`. Proofs about
translated functions use these and the frontend's lookup lemmas, never the
program's text, so their terms stay the size of the function proved. -/

@[expose] public section

namespace Proofs
open Cxx

/-- Running `m` from state `s` with oracle `o`. -/
abbrev runM {α} (m : M α) (o : Nat → Nat) (s : St) : Except Abrupt α × St := ((m.run).run o) s

/-- A call whose body returns `v`: the result is `v`, with the caller's locals
restored. -/
theorem callFunc_ret {P : Program} {L : Lib} {n : Nat} {f : String} {vs : List Val}
    {fn : Func} {v : Val} {o : Nat → Nat} {s s' : St}
    (hlook : P.lookup f = some fn) (hlen : fn.params.length = vs.length)
    (hbody : runM (exec P L n fn.body) o { s with locals := fn.params.zip vs, uninit := [] }
      = (.error (.ret v), s')) :
    runM (callFunc P L (n + 1) f vs) o s = (.ok v, { s' with locals := s.locals, uninit := s.uninit }) := by
  simp only [runM] at hbody ⊢
  simp only [callFunc, hlook, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, modify, modifyGet,
    MonadStateOf.modifyGet, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    pure, ExceptT.pure, ReaderT.bind, ReaderT.run, ReaderT.pure, StateT.bind, StateT.run,
    StateT.get, StateT.modifyGet, StateT.pure, StateT.lift, Functor.map, StateT.map,
    ReaderT.instMonadLift, Id.run] at hbody ⊢
  simp only [hbody]
  rfl

/-- `callFunc_ret` in the form callers compose: only the oracle counter of the
caller's state changes, when the body leaves the ghost trace alone (`hev`;
`Proofs.Ghost.exec_events` gives it for a library that records no events) and
the closures the environment holds (`hh`; by default found by
`Proofs.held_of_body` from the body's run, for a library that does not change
them, `Proofs.Held`). -/
theorem callFunc_ret' {P : Program} {L : Lib} {n : Nat} {f : String} {vs : List Val}
    {fn : Func} {v : Val} {o : Nat → Nat} {s s' : St}
    (hlook : P.lookup f = some fn) (hlen : fn.params.length = vs.length)
    (hbody : runM (exec P L n fn.body) o { s with locals := fn.params.zip vs, uninit := [] }
      = (.error (.ret v), s')) (hev : s'.events = s.events)
    (hh : s'.held = s.held := by exact Proofs.held_of_body ‹_›) :
    runM (callFunc P L (n + 1) f vs) o s = (.ok v, { s with tick := s'.tick }) := by
  rw [callFunc_ret hlook hlen hbody]
  cases s; cases s'; simp only at hev hh; subst hev; subst hh; rfl

/-! How `Val.cmp` on integers shows up after unfolding, as `decide`s. -/

theorem cmp_ne_lt (a b : Int) :
    ((if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) != Ordering.lt)
      = decide (b ≤ a) := by
  rcases Int.lt_trichotomy a b with h | rfl | h
  · simp [h, Int.ne_of_lt h, Int.not_le.mpr h]
  · simp
  · simp [Int.not_lt.mpr (Int.le_of_lt h), Int.ne_of_gt h, Int.le_of_lt h]

theorem cmp_eq_lt (a b : Int) :
    ((if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) == Ordering.lt)
      = decide (a < b) := by
  rcases Int.lt_trichotomy a b with h | rfl | h
  · simp [h, Int.ne_of_lt h, Int.not_le.mpr h]
  · simp
  · simp [Int.not_lt.mpr (Int.le_of_lt h), Int.ne_of_gt h, Int.le_of_lt h]

theorem cmp_eq_eq (a b : Int) :
    ((if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) == Ordering.eq)
      = decide (a = b) := by
  rcases Int.lt_trichotomy a b with h | rfl | h
  · simp [h, Int.ne_of_lt h, Int.not_le.mpr h]
  · simp
  · simp [Int.not_lt.mpr (Int.le_of_lt h), Int.ne_of_gt h, Int.le_of_lt h]

theorem cmp_eq_gt (a b : Int) :
    ((if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) == Ordering.gt)
      = decide (b < a) := by
  rcases Int.lt_trichotomy a b with h | rfl | h
  · simp [h, Int.ne_of_lt h, Int.not_lt.mpr (Int.le_of_lt h)]
  · simp
  · simp [Int.not_lt.mpr (Int.le_of_lt h), Int.ne_of_gt h, h]

theorem cmp_ne_gt (a b : Int) :
    ((if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) != Ordering.gt)
      = decide (a ≤ b) := by
  rcases Int.lt_trichotomy a b with h | rfl | h
  · simp [h, Int.ne_of_lt h, Int.le_of_lt h]
  · simp
  · simp [Int.not_lt.mpr (Int.le_of_lt h), Int.ne_of_gt h, Int.not_le.mpr h]

/-- The partial forms left when simp settles the outer `a < b` first. -/
theorem eq_gt_eq_lt (p : Prop) [Decidable p] :
    ((if p then Ordering.eq else Ordering.gt) = Ordering.lt) = False := by
  by_cases h : p <;> simp [h]

theorem eq_gt_ne_lt (p : Prop) [Decidable p] :
    ((if p then Ordering.eq else Ordering.gt) != Ordering.lt) = true := by
  by_cases h : p <;> simp [h]

theorem lt_gt_beq_eq (p : Prop) [Decidable p] :
    ((if p then Ordering.lt else Ordering.gt) == Ordering.eq) = false := by
  by_cases h : p <;> simp [h]

theorem eq_gt_beq_eq (p : Prop) [Decidable p] :
    ((if p then Ordering.eq else Ordering.gt) == Ordering.eq) = decide p := by
  by_cases h : p <;> simp [h]

/-! Running composite computations, so proofs can rewrite statement by
statement instead of unfolding the monad. -/

theorem runM_pure {α} (a : α) (o : Nat → Nat) (s : St) : runM (pure a : M α) o s = (.ok a, s) := rfl

theorem runM_throw {α} (e : Abrupt) (o : Nat → Nat) (s : St) :
    runM (throw e : M α) o s = (.error e, s) := rfl

theorem runM_bind {α β} (x : M α) (f : α → M β) (o : Nat → Nat) (s : St) :
    runM (x >>= f) o s = match runM x o s with
      | (.ok a, s') => runM (f a) o s'
      | (.error e, s') => (.error e, s') := by
  simp only [runM, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, ReaderT.bind,
    ReaderT.run, StateT.bind]
  rcases ((x o) s) with ⟨r, s'⟩
  rcases r <;> rfl

theorem runM_tryCatch {α} (x : M α) (h : Abrupt → M α) (o : Nat → Nat) (s : St) :
    runM (tryCatch x h) o s = match runM x o s with
      | (.ok a, s') => (.ok a, s')
      | (.error e, s') => runM (h e) o s' := by
  simp only [runM, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.mk,
    ExceptT.run, bind, ReaderT.bind, ReaderT.run, StateT.bind, pure, ReaderT.pure, StateT.pure]
  rcases ((x o) s) with ⟨r, s'⟩
  rcases r <;> rfl

/-- Lookups through `setLocal`'s update. -/
@[simp] theorem lookup_filter_ne (l : List (Nat × Val)) (a b : Nat) :
    (l.filter (fun x => x.1 != b)).lookup a = if a = b then none else l.lookup a := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : k = b
    · subst hk
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases ha : a = k
      · simp [ha]
      · have : (a == k) = false := by simpa using ha
        simp [ha, List.lookup, this]
    · have h1 : (k != b) = true := by simpa using hk
      simp only [List.filter_cons, h1, ↓reduceIte, List.lookup]
      by_cases ha : a = k
      · subst ha; simp [hk]
      · have h2 : (a == k) = false := by simpa using ha
        simp only [h2, ih]

/-- A `for` loop over a condition, by an invariant indexed by the iterations
left: the condition holds while some are left, and each body-and-step brings
the count down by one. -/
theorem loop_inv {P : Program} {L : Lib} {c : Expr} {b st : Stmt} {o : Nat → Nat} {K : Nat}
    (Inv : Nat → St → Prop)
    (hstop : ∀ m s, Inv 0 s → runM (eval P L (m + K) c) o s = (.ok (.bool false), s))
    (hcont : ∀ m k s, Inv (k + 1) s → runM (eval P L (m + K) c) o s = (.ok (.bool true), s))
    (hbody : ∀ m k s, Inv (k + 1) s → ∃ s₁ s₂, runM (exec P L (m + K) b) o s = (.ok (), s₁) ∧
      runM (exec P L (m + K) st) o s₁ = (.ok (), s₂) ∧ Inv k s₂) :
    ∀ k m s, Inv k s →
      ∃ s', runM (exec P L (m + K + k + 1) (.loop c b st)) o s = (.ok (), s') ∧ Inv 0 s' := by
  intro k
  induction k with
  | zero =>
    intro m s h
    refine ⟨s, ?_, h⟩
    simp only [Nat.add_zero, exec, runM_bind, hstop m s h]
    rfl
  | succ k ih =>
    intro m s h
    obtain ⟨s₁, s₂, h1, h2, h3⟩ := hbody (m + k + 1) k s h
    obtain ⟨s', h4, h5⟩ := ih m s₂ h3
    refine ⟨s', ?_, h5⟩
    have hf : m + K + (k + 1) + 1 = (m + k + 1 + K) + 1 := by omega
    rw [hf]
    have hc := hcont (m + k + 1) k s h
    simp only [exec, runM_bind, hc, asBool, runM_pure, ↓reduceIte, runM_tryCatch, h1, h2]
    have : m + k + 1 + K = m + K + k + 1 := by omega
    rw [this, h4]

theorem runM_setLocal (x : Nat) (v : Val) (o : Nat → Nat) (s : St) :
    runM (setLocal x v) o s =
      (.ok (), { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }) :=
  rfl

theorem runM_getLocal {x : Nat} {v : Val} {o : Nat → Nat} {s : St} (hu : s.uninit.contains x = false)
    (hl : s.locals.lookup x = some v) : runM (getLocal x) o s = (.ok v, s) := by
  simp only [runM, getLocal, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, get,
    getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ReaderT.bind,
    ReaderT.run, StateT.bind, StateT.get, pure, ExceptT.pure, ReaderT.pure, StateT.pure,
    Functor.map, StateT.map, hu, hl, Bool.false_eq_true, ↓reduceIte]

/-- A range-`for` over a list, by an invariant on the elements left. The body
may finish or `continue`. -/
theorem forEachLoop_inv {P : Program} {L : Lib} {x : Nat} {b : Stmt} {o : Nat → Nat} {K : Nat}
    (Inv : List Val → St → Prop)
    (hbody : ∀ m v vs s, Inv (v :: vs) s → ∃ s',
      (runM (exec P L (m + K) b) o
          { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }
          = (.ok (), s') ∨
        runM (exec P L (m + K) b) o
          { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }
          = (.error .cont, s')) ∧ Inv vs s') :
    ∀ vs m s, Inv vs s →
      ∃ s', runM (forEachLoop P L (m + K + vs.length + 1) x vs b) o s = (.ok (), s') ∧ Inv [] s' := by
  intro vs
  induction vs with
  | nil => intro m s h; exact ⟨s, rfl, h⟩
  | cons v vs ih =>
    intro m s h
    obtain ⟨s₁, hb, h1⟩ := hbody (m + vs.length + 1) v vs s h
    obtain ⟨s', h2, h3⟩ := ih m s₁ h1
    refine ⟨s', ?_, h3⟩
    have hf : m + K + (v :: vs).length + 1 = (m + vs.length + 1 + K) + 1 := by simp; omega
    rw [hf]
    have : m + vs.length + 1 + K = m + K + vs.length + 1 := by omega
    rcases hb with hb | hb <;>
    · simp only [forEachLoop, runM_bind, runM_setLocal, runM_tryCatch, hb, runM_pure, ↓reduceIte]
      rw [this, h2]

/-! Integer operations in range, as conditional rewrites: `simp (disch := omega)`
settles the overflow checks from the hypotheses in context. -/

theorem checked_i64 {z : Int} (h1 : -9223372036854775808 ≤ z) (h2 : z ≤ 9223372036854775807) :
    checked .i64 z = some z := by
  simp [checked, IntKind.inRange, IntKind.signed, IntKind.min, IntKind.max, IntKind.width]; omega

theorem checked_i32 {z : Int} (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    checked .i32 z = some z := by
  simp [checked, IntKind.inRange, IntKind.signed, IntKind.min, IntKind.max, IntKind.width]; omega

theorem checked_u64 (z : Int) : checked .u64 z = some (IntKind.u64.wrap z) := rfl

theorem wrap_u64 {z : Int} (h0 : 0 ≤ z) (h1 : z < 18446744073709551616) : IntKind.u64.wrap z = z := by
  simp [IntKind.wrap, IntKind.signed, IntKind.width]; exact Int.emod_eq_of_lt h0 h1

theorem wrap_i64 {z : Int} (h0 : 0 ≤ z) (h1 : z ≤ 9223372036854775807) : IntKind.i64.wrap z = z := by
  simp [IntKind.wrap, IntKind.signed, IntKind.width, IntKind.max]
  rw [Int.emod_eq_of_lt h0 (by omega)]; omega

/-- A spec proved for fuel `k + c` holds for every fuel `n ≥ c`: the form simp
can apply at whatever fuel a call site has left. -/
theorem fuel_ge {α : Sort _} {f : Nat → α} {c : Nat} {r : α} (h : ∀ k, f (k + c) = r) (n : Nat)
    (hn : c ≤ n) : f n = r := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + c := ⟨n - c, by omega⟩
  exact h k

end Proofs
