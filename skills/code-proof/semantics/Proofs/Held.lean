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

public import Proofs.Exec
public import Core.Lib

/-! The closures the environment holds (`St.held`): a run whose libraries do
not change them leaves them as it found them (`KeepsHeld`), as the trace's
`Keeps` (`Proofs.Ghost`). Only the environment layer's `$held` models change
them (`CxxLib.withEnv`); `callFunc_ret'` finds its `hh` with `held_of_run`
from an instance of `LibKeepsHeld` for the library. -/

@[expose] public section

namespace Proofs
open Cxx

/-- `x` leaves the closures the environment holds as it found them. -/
def KeepsHeld {α} (x : M α) : Prop := ∀ o s, (runM x o s).2.held = s.held

theorem KeepsHeld.pure {α} (a : α) : KeepsHeld (pure a : M α) := fun _ _ => rfl

theorem KeepsHeld.throw {α} (e : Abrupt) : KeepsHeld (throw e : M α) := fun _ _ => rfl

theorem KeepsHeld.bind {α β} {x : M α} {f : α → M β} (hx : KeepsHeld x) (hf : ∀ a, KeepsHeld (f a)) :
    KeepsHeld (x >>= f) := by
  intro o s
  rw [runM_bind]
  rcases h : runM x o s with ⟨r, s'⟩
  have hs : s'.held = s.held := by rw [← hx o s, h]
  rcases r with e | a
  · exact hs
  · exact (hf a o s').trans hs

theorem KeepsHeld.tryCatch {α} {x : M α} {h : Abrupt → M α} (hx : KeepsHeld x) (hh : ∀ e, KeepsHeld (h e)) :
    KeepsHeld (tryCatch x h) := by
  intro o s
  rw [runM_tryCatch]
  rcases hr : runM x o s with ⟨r, s'⟩
  have hs : s'.held = s.held := by rw [← hx o s, hr]
  rcases r with e | a
  · exact (hh e o s').trans hs
  · exact hs

theorem KeepsHeld.tryCatch' {α} {x : M α} {h : Abrupt → M α} (hx : KeepsHeld x) (hh : ∀ e, KeepsHeld (h e)) :
    KeepsHeld (MonadExcept.tryCatch x h) := KeepsHeld.tryCatch hx hh

theorem KeepsHeld.ite {α} {c : Prop} [Decidable c] {a b : M α} (ha : KeepsHeld a) (hb : KeepsHeld b) :
    KeepsHeld (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem KeepsHeld.get : KeepsHeld (get : M St) := fun _ _ => rfl

theorem KeepsHeld.read : KeepsHeld (read : M (Nat → Nat)) := fun _ _ => rfl

/-- A state update that does not touch the held closures. -/
theorem KeepsHeld.modify {f : St → St} (hf : ∀ s, (f s).held = s.held) : KeepsHeld (modify f : M Unit) :=
  fun _ s => hf s

theorem KeepsHeld.set {s' : St} (h : ∀ s : St, s'.held = s.held) : KeepsHeld (set s' : M Unit) :=
  fun _ s => h s

theorem keepsHeld_choose (n : Nat) : KeepsHeld (choose n) := fun _ _ => rfl

theorem keepsHeld_getLocal (x : Nat) : KeepsHeld (getLocal x) := by
  intro o s
  simp only [getLocal, runM, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, get,
    getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ReaderT.bind,
    ReaderT.run, StateT.bind, StateT.get, pure, ExceptT.pure, ReaderT.pure, StateT.pure,
    Functor.map, StateT.map]
  split
  · rfl
  · rcases hl : s.locals.lookup x with _ | v <;> simp only [hl] <;> rfl

theorem keepsHeld_setLocal (x : Nat) (v : Val) : KeepsHeld (setLocal x v) := fun _ _ => rfl

theorem keepsHeld_asInt (v : Val) : KeepsHeld (asInt v) := by
  intro o s; unfold asInt; split <;> rfl

theorem keepsHeld_asBool (v : Val) : KeepsHeld (asBool v) := by
  intro o s; unfold asBool; split <;> rfl

theorem keepsHeld_fieldOf (v : Val) (i : Nat) : KeepsHeld (fieldOf v i) := by
  intro o s; unfold fieldOf; split
  · split <;> rfl
  · rfl

theorem keepsHeld_setField (v : Val) (i : Nat) (f : Val) : KeepsHeld (setField v i f) := by
  intro o s; unfold setField; split
  · split <;> rfl
  · rfl

theorem keepsHeld_elemOf (v i : Val) : KeepsHeld (elemOf v i) := by
  unfold elemOf
  refine KeepsHeld.bind (keepsHeld_asInt _) fun ⟨_, z⟩ => ?_
  intro o s
  simp only
  repeat' (first | rfl | split)

theorem keepsHeld_setElem (v i e : Val) : KeepsHeld (setElem v i e) := by
  unfold setElem
  refine KeepsHeld.bind (keepsHeld_asInt _) fun ⟨_, z⟩ => ?_
  intro o s
  simp only
  repeat' (first | rfl | split)

theorem keepsHeld_evalBin (op : BinOp) (a b : Val) : KeepsHeld (evalBin op a b) := by
  unfold evalBin
  refine KeepsHeld.bind (keepsHeld_asInt _) fun ⟨k, x⟩ => KeepsHeld.bind (keepsHeld_asInt _) fun ⟨k', y⟩ => ?_
  intro o s
  simp only
  split
  · rfl
  · split <;> rfl

theorem keepsHeld_evalCmp (op : CmpOp) (a b : Val) : KeepsHeld (evalCmp op a b) := by
  intro o s; unfold evalCmp; split <;> rfl

theorem keepsHeld_permute {α} (n : Nat) : ∀ (xs : List α), KeepsHeld (permute n xs) := by
  induction n with
  | zero => intro xs; simp only [permute]; exact KeepsHeld.throw _
  | succ n ih =>
    intro xs
    cases xs with
    | nil => simp only [permute]; exact KeepsHeld.pure _
    | cons x xs =>
      simp only [permute]
      exact KeepsHeld.bind (keepsHeld_choose _) fun _ => KeepsHeld.bind (ih _) fun _ => KeepsHeld.pure _

theorem keepsHeld_elements (n : Nat) (v : Val) : KeepsHeld (elements n v) := by
  cases v <;> (try simp only [elements]) <;>
    first | exact KeepsHeld.pure _ | exact KeepsHeld.throw _ | exact keepsHeld_permute n _

/-- With libraries that keep the held closures, so does every run. -/
theorem exec_keepsHeld (P : Program) (L : Lib) (hL : ∀ f args, KeepsHeld (L f args)) : ∀ n,
    (∀ e, KeepsHeld (eval P L n e)) ∧
    (∀ es, KeepsHeld (evalList P L n es)) ∧
    (∀ f vs, KeepsHeld (callFunc P L n f vs)) ∧
    (∀ p, KeepsHeld (readPlace P L n p)) ∧
    (∀ p v, KeepsHeld (writePlace P L n p v)) ∧
    (∀ s, KeepsHeld (exec P L n s)) ∧
    (∀ ss, KeepsHeld (execList P L n ss)) ∧
    (∀ x vs b, KeepsHeld (forEachLoop P L n x vs b)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      first
      | (simp only [eval]; exact KeepsHeld.throw _)
      | (simp only [evalList]; exact KeepsHeld.throw _)
      | (simp only [callFunc]; exact KeepsHeld.throw _)
      | (simp only [readPlace]; exact KeepsHeld.throw _)
      | (simp only [writePlace]; exact KeepsHeld.throw _)
      | (simp only [exec]; exact KeepsHeld.throw _)
      | (simp only [execList]; exact KeepsHeld.throw _)
      | (simp only [forEachLoop]; exact KeepsHeld.throw _)
  | succ n ih =>
    obtain ⟨he, hes, hf, hr, hw, hx, hxs, hfe⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      cases e <;> (try simp only [eval]) <;>
        repeat' (first
          | with_reducible exact KeepsHeld.pure _
          | with_reducible exact KeepsHeld.throw _
          | with_reducible exact keepsHeld_getLocal _
          | with_reducible exact keepsHeld_fieldOf _ _
          | with_reducible exact keepsHeld_elemOf _ _
          | with_reducible exact keepsHeld_asInt _
          | with_reducible exact keepsHeld_asBool _
          | with_reducible exact keepsHeld_evalBin _ _ _
          | with_reducible exact keepsHeld_evalCmp _ _ _
          | with_reducible exact hL _ _
          | with_reducible apply he
          | with_reducible apply hes
          | with_reducible apply hf
          | with_reducible refine KeepsHeld.bind ?_ (fun _ => ?_)
          | with_reducible apply KeepsHeld.ite
          | split)
    · intro es
      cases es <;> (try simp only [evalList]) <;>
        repeat' (first
          | with_reducible exact KeepsHeld.pure _
          | with_reducible apply he
          | with_reducible apply hes
          | with_reducible refine KeepsHeld.bind ?_ (fun _ => ?_))
    · intro f vs
      simp only [callFunc]
      repeat' (first
        | with_reducible exact KeepsHeld.pure _
        | with_reducible exact KeepsHeld.throw _
        | with_reducible exact KeepsHeld.get
        | with_reducible exact KeepsHeld.modify (fun _ => rfl)
        | with_reducible apply hx
        | with_reducible refine KeepsHeld.bind ?_ (fun _ => ?_)
        | with_reducible refine KeepsHeld.tryCatch' ?_ (fun _ => ?_)
        | with_reducible apply KeepsHeld.ite
        | split)
    · intro p
      cases p <;> (try simp only [readPlace]) <;>
        repeat' (first
          | with_reducible exact KeepsHeld.pure _
          | with_reducible exact keepsHeld_getLocal _
          | with_reducible exact keepsHeld_fieldOf _ _
          | with_reducible exact keepsHeld_elemOf _ _
          | with_reducible apply he
          | with_reducible apply hr
          | with_reducible refine KeepsHeld.bind ?_ (fun _ => ?_))
    · intro p v
      cases p <;> (try simp only [writePlace]) <;>
        repeat' (first
          | with_reducible exact KeepsHeld.pure _
          | with_reducible exact KeepsHeld.throw _
          | with_reducible exact keepsHeld_setLocal _ _
          | with_reducible exact keepsHeld_fieldOf _ _
          | with_reducible exact keepsHeld_setField _ _ _
          | with_reducible exact keepsHeld_setElem _ _ _
          | with_reducible apply he
          | with_reducible apply hr
          | with_reducible apply hw
          | with_reducible refine KeepsHeld.bind ?_ (fun _ => ?_)
          | with_reducible apply KeepsHeld.ite
          | split)
    · intro st
      cases st
      case ret oe => cases oe <;> rw [exec] <;>
          repeat' (first
            | with_reducible exact KeepsHeld.pure _
            | with_reducible exact KeepsHeld.throw _
            | with_reducible apply he
            | with_reducible refine KeepsHeld.bind ?_ (fun _ => ?_))
      all_goals (try rw [exec]) <;>
        repeat' (first
          | with_reducible exact KeepsHeld.pure _
          | with_reducible exact KeepsHeld.throw _
          | with_reducible exact KeepsHeld.modify (fun _ => rfl)
          | with_reducible exact keepsHeld_setLocal _ _
          | with_reducible exact keepsHeld_asBool _
          | with_reducible exact keepsHeld_choose _
          | with_reducible exact keepsHeld_elements _ _
          | with_reducible exact hL _ _
          | with_reducible apply he
          | with_reducible apply hes
          | with_reducible apply hr
          | with_reducible apply hw
          | with_reducible apply hx
          | with_reducible apply hxs
          | with_reducible apply hfe
          | with_reducible refine KeepsHeld.bind ?_ (fun _ => ?_)
          | with_reducible refine KeepsHeld.tryCatch' ?_ (fun _ => ?_)
          | with_reducible apply KeepsHeld.ite
          | split)
    · intro ss
      cases ss <;> (try simp only [execList]) <;>
        repeat' (first
          | with_reducible exact KeepsHeld.pure _
          | with_reducible apply hx
          | with_reducible apply hxs
          | with_reducible refine KeepsHeld.bind ?_ (fun _ => ?_))
    · intro x vs b
      cases vs <;> (try rw [forEachLoop]) <;>
        repeat' (first
          | with_reducible exact KeepsHeld.pure _
          | with_reducible exact KeepsHeld.throw _
          | with_reducible exact keepsHeld_setLocal _ _
          | with_reducible apply hx
          | with_reducible apply hfe
          | with_reducible refine KeepsHeld.bind ?_ (fun _ => ?_)
          | with_reducible refine KeepsHeld.tryCatch' ?_ (fun _ => ?_)
          | with_reducible apply KeepsHeld.ite
          | split)

/-- The form `callFunc_ret'` takes. -/
theorem exec_held {P : Program} {L : Lib} (hL : ∀ f args, KeepsHeld (L f args)) {n : Nat} {st : Stmt}
    {o : Nat → Nat} {s s' : St} {r : Except Abrupt Unit} (h : runM (exec P L n st) o s = (r, s')) :
    s'.held = s.held := by
  have := (exec_keepsHeld P L hL n).2.2.2.2.2.1 st o s
  rw [h] at this
  exact this


/-- A library none of whose calls changes the held closures. -/
class LibKeepsHeld (L : Lib) : Prop where
  keeps : ∀ f args, KeepsHeld (L f args)

/-- `exec_held` for a library with a `LibKeepsHeld` instance: `callFunc_ret'`'s
default `hh`. -/
theorem held_of_run {P : Program} {L : Lib} [hL : LibKeepsHeld L] {n : Nat} {st : Stmt}
    {o : Nat → Nat} {s s' : St} {r : Except Abrupt Unit} (h : runM (exec P L n st) o s = (r, s')) :
    s'.held = s.held := exec_held hL.keeps h

/-- `held_of_run` for a callee's body, run from the caller's state with the
callee's frame (`callFunc_ret'`'s default `hh`). -/
theorem held_of_body {P : Program} {L : Lib} [hL : LibKeepsHeld L] {n : Nat} {st : Stmt}
    {o : Nat → Nat} {s s' : St} {ls : List (Nat × Val)} {us : List Nat} {r : Except Abrupt Unit}
    (h : runM (exec P L n st) o { s with locals := ls, uninit := us } = (r, s')) :
    s'.held = s.held := (exec_held hL.keeps h).trans rfl

/-! Library models keep the held closures: the leaves they are built from. -/

theorem keepsHeld_stuck {α} (f : String) (args : List Val) : KeepsHeld (CxxLib.stuck f args : M α) :=
  KeepsHeld.throw _

/-- Leaves of the library models: values, throws, choices. -/
macro "keepsHeld_leaf" : tactic => `(tactic| repeat' (first
  | exact KeepsHeld.pure _
  | exact KeepsHeld.throw _
  | exact keepsHeld_stuck _ _
  | exact keepsHeld_choose _
  | exact keepsHeld_permute _ _
  | refine KeepsHeld.bind ?_ (fun _ => ?_)
  | apply KeepsHeld.ite
  | split))

theorem keepsHeld_forIn {α β} (xs : List α) (b : β) (f : α → β → M (ForInStep β))
    (hf : ∀ a b, KeepsHeld (f a b)) : KeepsHeld (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact KeepsHeld.pure _
  | cons x xs ih =>
    simp only [List.forIn_cons]
    refine KeepsHeld.bind (hf x b) fun r => ?_
    cases r with
    | done b' => exact KeepsHeld.pure _
    | yield b' => exact ih b'

end Proofs
