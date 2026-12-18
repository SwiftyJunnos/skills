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

/-! The ghost event trace, part 1: a run whose libraries record no events leaves
the trace as it found it (`Keeps`). Construct lemmas that state a whole final
state (`callFunc_ret'`) take this as a hypothesis; `exec_keeps` and
`stdLib_keeps` discharge it. Part 2, the erasure theorem, is `Proofs.Erasure`.
-/

@[expose] public section

namespace Proofs
open Cxx

/-- `x` leaves the ghost trace as it found it. -/
def Keeps {α} (x : M α) : Prop := ∀ o s, (runM x o s).2.events = s.events

theorem Keeps.pure {α} (a : α) : Keeps (pure a : M α) := fun _ _ => rfl

theorem Keeps.throw {α} (e : Abrupt) : Keeps (throw e : M α) := fun _ _ => rfl

theorem Keeps.bind {α β} {x : M α} {f : α → M β} (hx : Keeps x) (hf : ∀ a, Keeps (f a)) :
    Keeps (x >>= f) := by
  intro o s
  rw [runM_bind]
  rcases h : runM x o s with ⟨r, s'⟩
  have hs : s'.events = s.events := by rw [← hx o s, h]
  rcases r with e | a
  · exact hs
  · exact (hf a o s').trans hs

theorem Keeps.tryCatch {α} {x : M α} {h : Abrupt → M α} (hx : Keeps x) (hh : ∀ e, Keeps (h e)) :
    Keeps (tryCatch x h) := by
  intro o s
  rw [runM_tryCatch]
  rcases hr : runM x o s with ⟨r, s'⟩
  have hs : s'.events = s.events := by rw [← hx o s, hr]
  rcases r with e | a
  · exact (hh e o s').trans hs
  · exact hs

theorem Keeps.tryCatch' {α} {x : M α} {h : Abrupt → M α} (hx : Keeps x) (hh : ∀ e, Keeps (h e)) :
    Keeps (MonadExcept.tryCatch x h) := Keeps.tryCatch hx hh

theorem Keeps.ite {α} {c : Prop} [Decidable c] {a b : M α} (ha : Keeps a) (hb : Keeps b) :
    Keeps (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem Keeps.get : Keeps (get : M St) := fun _ _ => rfl

theorem Keeps.read : Keeps (read : M (Nat → Nat)) := fun _ _ => rfl

/-- A state update that does not touch the trace. -/
theorem Keeps.modify {f : St → St} (hf : ∀ s, (f s).events = s.events) : Keeps (modify f : M Unit) :=
  fun _ s => hf s

theorem Keeps.set {s' : St} (h : ∀ s : St, s'.events = s.events) : Keeps (set s' : M Unit) :=
  fun _ s => h s

theorem keeps_choose (n : Nat) : Keeps (choose n) := fun _ _ => rfl

theorem keeps_getLocal (x : Nat) : Keeps (getLocal x) := by
  intro o s
  simp only [getLocal, runM, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, get,
    getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ReaderT.bind,
    ReaderT.run, StateT.bind, StateT.get, pure, ExceptT.pure, ReaderT.pure, StateT.pure,
    Functor.map, StateT.map]
  split
  · rfl
  · rcases hl : s.locals.lookup x with _ | v <;> simp only [hl] <;> rfl

theorem keeps_setLocal (x : Nat) (v : Val) : Keeps (setLocal x v) := fun _ _ => rfl

theorem keeps_asInt (v : Val) : Keeps (asInt v) := by
  intro o s; unfold asInt; split <;> rfl

theorem keeps_asBool (v : Val) : Keeps (asBool v) := by
  intro o s; unfold asBool; split <;> rfl

theorem keeps_fieldOf (v : Val) (i : Nat) : Keeps (fieldOf v i) := by
  intro o s; unfold fieldOf; split
  · split <;> rfl
  · rfl

theorem keeps_setField (v : Val) (i : Nat) (f : Val) : Keeps (setField v i f) := by
  intro o s; unfold setField; split
  · split <;> rfl
  · rfl

theorem keeps_elemOf (v i : Val) : Keeps (elemOf v i) := by
  unfold elemOf
  refine Keeps.bind (keeps_asInt _) fun ⟨_, z⟩ => ?_
  intro o s
  simp only
  repeat' (first | rfl | split)

theorem keeps_setElem (v i e : Val) : Keeps (setElem v i e) := by
  unfold setElem
  refine Keeps.bind (keeps_asInt _) fun ⟨_, z⟩ => ?_
  intro o s
  simp only
  repeat' (first | rfl | split)

theorem keeps_evalBin (op : BinOp) (a b : Val) : Keeps (evalBin op a b) := by
  unfold evalBin
  refine Keeps.bind (keeps_asInt _) fun ⟨k, x⟩ => Keeps.bind (keeps_asInt _) fun ⟨k', y⟩ => ?_
  intro o s
  simp only
  split
  · rfl
  · split <;> rfl

theorem keeps_evalCmp (op : CmpOp) (a b : Val) : Keeps (evalCmp op a b) := by
  intro o s; unfold evalCmp; split <;> rfl

theorem keeps_permute {α} (n : Nat) : ∀ (xs : List α), Keeps (permute n xs) := by
  induction n with
  | zero => intro xs; simp only [permute]; exact Keeps.throw _
  | succ n ih =>
    intro xs
    cases xs with
    | nil => simp only [permute]; exact Keeps.pure _
    | cons x xs =>
      simp only [permute]
      exact Keeps.bind (keeps_choose _) fun _ => Keeps.bind (ih _) fun _ => Keeps.pure _

theorem keeps_elements (n : Nat) (v : Val) : Keeps (elements n v) := by
  cases v <;> (try simp only [elements]) <;>
    first | exact Keeps.pure _ | exact Keeps.throw _ | exact keeps_permute n _

/-- With libraries that keep the trace, so does every run. -/
theorem exec_keeps (P : Program) (L : Lib) (hL : ∀ f args, Keeps (L f args)) : ∀ n,
    (∀ e, Keeps (eval P L n e)) ∧
    (∀ es, Keeps (evalList P L n es)) ∧
    (∀ f vs, Keeps (callFunc P L n f vs)) ∧
    (∀ p, Keeps (readPlace P L n p)) ∧
    (∀ p v, Keeps (writePlace P L n p v)) ∧
    (∀ s, Keeps (exec P L n s)) ∧
    (∀ ss, Keeps (execList P L n ss)) ∧
    (∀ x vs b, Keeps (forEachLoop P L n x vs b)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      first
      | (simp only [eval]; exact Keeps.throw _)
      | (simp only [evalList]; exact Keeps.throw _)
      | (simp only [callFunc]; exact Keeps.throw _)
      | (simp only [readPlace]; exact Keeps.throw _)
      | (simp only [writePlace]; exact Keeps.throw _)
      | (simp only [exec]; exact Keeps.throw _)
      | (simp only [execList]; exact Keeps.throw _)
      | (simp only [forEachLoop]; exact Keeps.throw _)
  | succ n ih =>
    obtain ⟨he, hes, hf, hr, hw, hx, hxs, hfe⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      cases e <;> (try simp only [eval]) <;>
        repeat' (first
          | with_reducible exact Keeps.pure _
          | with_reducible exact Keeps.throw _
          | with_reducible exact keeps_getLocal _
          | with_reducible exact keeps_fieldOf _ _
          | with_reducible exact keeps_elemOf _ _
          | with_reducible exact keeps_asInt _
          | with_reducible exact keeps_asBool _
          | with_reducible exact keeps_evalBin _ _ _
          | with_reducible exact keeps_evalCmp _ _ _
          | with_reducible exact hL _ _
          | with_reducible apply he
          | with_reducible apply hes
          | with_reducible apply hf
          | with_reducible refine Keeps.bind ?_ (fun _ => ?_)
          | with_reducible apply Keeps.ite
          | split)
    · intro es
      cases es <;> (try simp only [evalList]) <;>
        repeat' (first
          | with_reducible exact Keeps.pure _
          | with_reducible apply he
          | with_reducible apply hes
          | with_reducible refine Keeps.bind ?_ (fun _ => ?_))
    · intro f vs
      simp only [callFunc]
      repeat' (first
        | with_reducible exact Keeps.pure _
        | with_reducible exact Keeps.throw _
        | with_reducible exact Keeps.get
        | with_reducible exact Keeps.modify (fun _ => rfl)
        | with_reducible apply hx
        | with_reducible refine Keeps.bind ?_ (fun _ => ?_)
        | with_reducible refine Keeps.tryCatch' ?_ (fun _ => ?_)
        | with_reducible apply Keeps.ite
        | split)
    · intro p
      cases p <;> (try simp only [readPlace]) <;>
        repeat' (first
          | with_reducible exact Keeps.pure _
          | with_reducible exact keeps_getLocal _
          | with_reducible exact keeps_fieldOf _ _
          | with_reducible exact keeps_elemOf _ _
          | with_reducible apply he
          | with_reducible apply hr
          | with_reducible refine Keeps.bind ?_ (fun _ => ?_))
    · intro p v
      cases p <;> (try simp only [writePlace]) <;>
        repeat' (first
          | with_reducible exact Keeps.pure _
          | with_reducible exact Keeps.throw _
          | with_reducible exact keeps_setLocal _ _
          | with_reducible exact keeps_fieldOf _ _
          | with_reducible exact keeps_setField _ _ _
          | with_reducible exact keeps_setElem _ _ _
          | with_reducible apply he
          | with_reducible apply hr
          | with_reducible apply hw
          | with_reducible refine Keeps.bind ?_ (fun _ => ?_)
          | with_reducible apply Keeps.ite
          | split)
    · intro st
      cases st
      case ret oe => cases oe <;> rw [exec] <;>
          repeat' (first
            | with_reducible exact Keeps.pure _
            | with_reducible exact Keeps.throw _
            | with_reducible apply he
            | with_reducible refine Keeps.bind ?_ (fun _ => ?_))
      all_goals (try rw [exec]) <;>
        repeat' (first
          | with_reducible exact Keeps.pure _
          | with_reducible exact Keeps.throw _
          | with_reducible exact Keeps.modify (fun _ => rfl)
          | with_reducible exact keeps_setLocal _ _
          | with_reducible exact keeps_asBool _
          | with_reducible exact keeps_choose _
          | with_reducible exact keeps_elements _ _
          | with_reducible exact hL _ _
          | with_reducible apply he
          | with_reducible apply hes
          | with_reducible apply hr
          | with_reducible apply hw
          | with_reducible apply hx
          | with_reducible apply hxs
          | with_reducible apply hfe
          | with_reducible refine Keeps.bind ?_ (fun _ => ?_)
          | with_reducible refine Keeps.tryCatch' ?_ (fun _ => ?_)
          | with_reducible apply Keeps.ite
          | split)
    · intro ss
      cases ss <;> (try simp only [execList]) <;>
        repeat' (first
          | with_reducible exact Keeps.pure _
          | with_reducible apply hx
          | with_reducible apply hxs
          | with_reducible refine Keeps.bind ?_ (fun _ => ?_))
    · intro x vs b
      cases vs <;> (try rw [forEachLoop]) <;>
        repeat' (first
          | with_reducible exact Keeps.pure _
          | with_reducible exact Keeps.throw _
          | with_reducible exact keeps_setLocal _ _
          | with_reducible apply hx
          | with_reducible apply hfe
          | with_reducible refine Keeps.bind ?_ (fun _ => ?_)
          | with_reducible refine Keeps.tryCatch' ?_ (fun _ => ?_)
          | with_reducible apply Keeps.ite
          | split)

/-- The form `callFunc_ret'` takes. -/
theorem exec_events {P : Program} {L : Lib} (hL : ∀ f args, Keeps (L f args)) {n : Nat} {st : Stmt}
    {o : Nat → Nat} {s s' : St} {r : Except Abrupt Unit} (h : runM (exec P L n st) o s = (r, s')) :
    s'.events = s.events := by
  have := (exec_keeps P L hL n).2.2.2.2.2.1 st o s
  rw [h] at this
  exact this

/-! Library models keep the trace: the leaves they are built from. -/

theorem keeps_stuck {α} (f : String) (args : List Val) : Keeps (CxxLib.stuck f args : M α) :=
  Keeps.throw _

/-- Leaves of the library models: values, throws, choices. -/
macro "keeps_leaf" : tactic => `(tactic| repeat' (first
  | exact Keeps.pure _
  | exact Keeps.throw _
  | exact keeps_stuck _ _
  | exact keeps_choose _
  | exact keeps_permute _ _
  | refine Keeps.bind ?_ (fun _ => ?_)
  | apply Keeps.ite
  | split))

theorem keeps_forIn {α β} (xs : List α) (b : β) (f : α → β → M (ForInStep β))
    (hf : ∀ a b, Keeps (f a b)) : Keeps (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact Keeps.pure _
  | cons x xs ih =>
    simp only [List.forIn_cons]
    refine Keeps.bind (hf x b) fun r => ?_
    cases r with
    | done b' => exact Keeps.pure _
    | yield b' => exact ih b'

end Proofs
