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

public import Proofs.Ghost
public import Core.Lib

/-! The ghost event trace, part 2: the erasure theorem. Two runs from states
that differ only in the trace, under libraries that agree up to the trace, agree
in everything but the trace (`erasure`); so a run with a traced environment has
exactly the outcomes of the run without it (`erasure_run`). The program can
therefore not observe the trace: it is ghost state. -/

@[expose] public section

namespace Proofs
open Cxx

/-- A state without its trace. -/
def _root_.Cxx.St.erase (s : St) : St := { s with events := [] }

theorem erase_eq {s t : St} : s.erase = t.erase ↔ s.locals = t.locals ∧ s.uninit = t.uninit ∧ s.tick = t.tick ∧ s.held = t.held := by
  cases s; cases t; simp [St.erase]

/-- `x` and `y` agree up to the trace: from states equal but for the trace,
they end the same way in states equal but for the trace. -/
def Sim {α} (x y : M α) : Prop :=
  ∀ o s t, s.erase = t.erase → (runM x o s).1 = (runM y o t).1 ∧ (runM x o s).2.erase = (runM y o t).2.erase

theorem Sim.pure {α} (a : α) : Sim (pure a : M α) (pure a) := fun _ _ _ h => ⟨rfl, h⟩

theorem Sim.throw {α} (e : Abrupt) : Sim (throw e : M α) (throw e) := fun _ _ _ h => ⟨rfl, h⟩

theorem Sim.bind {α β} {x x' : M α} {f f' : α → M β} (hx : Sim x x') (hf : ∀ a, Sim (f a) (f' a)) :
    Sim (x >>= f) (x' >>= f') := by
  intro o s t hst
  rw [runM_bind, runM_bind]
  obtain ⟨h1, h2⟩ := hx o s t hst
  rcases hr : runM x o s with ⟨r, s'⟩
  rcases hr' : runM x' o t with ⟨r', t'⟩
  rw [hr, hr'] at h1 h2
  simp only at h1 h2
  subst h1
  rcases r with e | a
  · exact ⟨rfl, h2⟩
  · exact hf a o s' t' h2

theorem Sim.tryCatch {α} {x x' : M α} {h h' : Abrupt → M α} (hx : Sim x x') (hh : ∀ e, Sim (h e) (h' e)) :
    Sim (MonadExcept.tryCatch x h) (MonadExcept.tryCatch x' h') := by
  intro o s t hst
  rw [runM_tryCatch, runM_tryCatch]
  obtain ⟨h1, h2⟩ := hx o s t hst
  rcases hr : runM x o s with ⟨r, s'⟩
  rcases hr' : runM x' o t with ⟨r', t'⟩
  rw [hr, hr'] at h1 h2
  simp only at h1 h2
  subst h1
  rcases r with e | a
  · exact hh e o s' t' h2
  · exact ⟨rfl, h2⟩

theorem Sim.ite {α} {c : Prop} [Decidable c] {a a' b b' : M α} (ha : Sim a a') (hb : Sim b b') :
    Sim (if c then a else b) (if c then a' else b') := by
  split
  · exact ha
  · exact hb

/-- Reading the state: the continuations are related on related states. -/
theorem Sim.get_bind {α} {f f' : St → M α} (hf : ∀ s t, s.erase = t.erase → Sim (f s) (f' t)) :
    Sim (get >>= f) (get >>= f') := by
  intro o s t hst
  exact hf s t hst o s t hst

theorem Sim.modify {f : St → St} (hf : ∀ s t, s.erase = t.erase → (f s).erase = (f t).erase) :
    Sim (modify f : M Unit) (modify f) := fun _ s t h => ⟨rfl, hf s t h⟩

theorem sim_choose (n : Nat) : Sim (choose n) (choose n) := by
  intro o s t hst
  obtain ⟨hl, hu, ht, hh⟩ := erase_eq.mp hst
  refine ⟨?_, ?_⟩
  · show Except.ok (o s.tick % n) = Except.ok (o t.tick % n); rw [ht]
  · show St.erase { s with tick := s.tick + 1 } = St.erase { t with tick := t.tick + 1 }
    rw [erase_eq]; exact ⟨hl, hu, by rw [ht], hh⟩

theorem sim_getLocal (x : Nat) : Sim (getLocal x) (getLocal x) := by
  intro o s t hst
  obtain ⟨hl, hu, _⟩ := erase_eq.mp hst
  simp only [getLocal, runM, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, get,
    getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ReaderT.bind,
    ReaderT.run, StateT.bind, StateT.get, pure, ExceptT.pure, ReaderT.pure, StateT.pure,
    Functor.map, StateT.map, hl, hu]
  split
  · exact ⟨rfl, hst⟩
  · rcases t.locals.lookup x with _ | v <;> exact ⟨rfl, hst⟩

theorem sim_setLocal (x : Nat) (v : Val) : Sim (setLocal x v) (setLocal x v) := by
  intro o s t hst
  obtain ⟨hl, hu, ht, hh⟩ := erase_eq.mp hst
  refine ⟨rfl, ?_⟩
  show St.erase { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x } =
    St.erase { t with locals := (x, v) :: t.locals.filter (·.1 != x), uninit := t.uninit.erase x }
  rw [erase_eq]; simp only [hl, hu, ht, hh, and_self]

/-- A computation that ignores the state and leaves it alone. -/
def Stateless {α} (x : M α) : Prop := ∀ o s, runM x o s = ((runM x o {}).1, s)

theorem Stateless.sim {α} {x : M α} (h : Stateless x) : Sim x x := by
  intro o s t hst
  rw [h o s, h o t]
  exact ⟨rfl, hst⟩

theorem sim_asInt (v : Val) : Sim (asInt v) (asInt v) := by
  apply Stateless.sim; intro o s; unfold asInt; split <;> rfl

theorem sim_asBool (v : Val) : Sim (asBool v) (asBool v) := by
  apply Stateless.sim; intro o s; unfold asBool; split <;> rfl

theorem sim_fieldOf (v : Val) (i : Nat) : Sim (fieldOf v i) (fieldOf v i) := by
  apply Stateless.sim; intro o s; unfold fieldOf; repeat' (first | rfl | split)

theorem sim_setField (v : Val) (i : Nat) (f : Val) : Sim (setField v i f) (setField v i f) := by
  apply Stateless.sim; intro o s; unfold setField; repeat' (first | rfl | split)

theorem sim_elemOf (v i : Val) : Sim (elemOf v i) (elemOf v i) := by
  unfold elemOf
  refine Sim.bind (sim_asInt _) fun ⟨_, z⟩ => ?_
  apply Stateless.sim; intro o s; simp only; repeat' (first | rfl | split)

theorem sim_setElem (v i e : Val) : Sim (setElem v i e) (setElem v i e) := by
  unfold setElem
  refine Sim.bind (sim_asInt _) fun ⟨_, z⟩ => ?_
  apply Stateless.sim; intro o s; simp only; repeat' (first | rfl | split)

theorem sim_evalBin (op : BinOp) (a b : Val) : Sim (evalBin op a b) (evalBin op a b) := by
  unfold evalBin
  refine Sim.bind (sim_asInt _) fun ⟨k, x⟩ => Sim.bind (sim_asInt _) fun ⟨k', y⟩ => ?_
  apply Stateless.sim; intro o s; simp only; repeat' (first | rfl | split)

theorem sim_evalCmp (op : CmpOp) (a b : Val) : Sim (evalCmp op a b) (evalCmp op a b) := by
  apply Stateless.sim; intro o s; unfold evalCmp; split <;> rfl

theorem sim_permute {α} (n : Nat) : ∀ (xs : List α), Sim (permute n xs) (permute n xs) := by
  induction n with
  | zero => intro xs; simp only [permute]; exact Sim.throw _
  | succ n ih =>
    intro xs
    cases xs with
    | nil => simp only [permute]; exact Sim.pure _
    | cons x xs =>
      simp only [permute]
      exact Sim.bind (sim_choose _) fun _ => Sim.bind (ih _) fun _ => Sim.pure _

theorem sim_elements (n : Nat) (v : Val) : Sim (elements n v) (elements n v) := by
  cases v <;> (try simp only [elements]) <;>
    first | exact Sim.pure _ | exact Sim.throw _ | exact sim_permute n _

/-- The erasure theorem, for every construct: under libraries that agree up
to the trace, the interpreter's functions agree up to the trace. -/
theorem erasure (P : Program) (L L' : Lib) (hL : ∀ f args, Sim (L f args) (L' f args)) : ∀ n,
    (∀ e, Sim (eval P L n e) (eval P L' n e)) ∧
    (∀ es, Sim (evalList P L n es) (evalList P L' n es)) ∧
    (∀ f vs, Sim (callFunc P L n f vs) (callFunc P L' n f vs)) ∧
    (∀ p, Sim (readPlace P L n p) (readPlace P L' n p)) ∧
    (∀ p v, Sim (writePlace P L n p v) (writePlace P L' n p v)) ∧
    (∀ s, Sim (exec P L n s) (exec P L' n s)) ∧
    (∀ ss, Sim (execList P L n ss) (execList P L' n ss)) ∧
    (∀ x vs b, Sim (forEachLoop P L n x vs b) (forEachLoop P L' n x vs b)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      first
      | (simp only [eval]; exact Sim.throw _)
      | (simp only [evalList]; exact Sim.throw _)
      | (simp only [callFunc]; exact Sim.throw _)
      | (simp only [readPlace]; exact Sim.throw _)
      | (simp only [writePlace]; exact Sim.throw _)
      | (simp only [exec]; exact Sim.throw _)
      | (simp only [execList]; exact Sim.throw _)
      | (simp only [forEachLoop]; exact Sim.throw _)
  | succ n ih =>
    obtain ⟨he, hes, hf, hr, hw, hx, hxs, hfe⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      cases e <;> (try simp only [eval]) <;>
        repeat' (first
          | with_reducible exact Sim.pure _
          | with_reducible exact Sim.throw _
          | with_reducible exact sim_getLocal _
          | with_reducible exact sim_fieldOf _ _
          | with_reducible exact sim_elemOf _ _
          | with_reducible exact sim_asInt _
          | with_reducible exact sim_asBool _
          | with_reducible exact sim_evalBin _ _ _
          | with_reducible exact sim_evalCmp _ _ _
          | with_reducible exact hL _ _
          | with_reducible apply he
          | with_reducible apply hes
          | with_reducible apply hf
          | with_reducible refine Sim.bind ?_ (fun _ => ?_)
          | with_reducible apply Sim.ite
          | split)
    · intro es
      cases es <;> (try simp only [evalList]) <;>
        repeat' (first
          | with_reducible exact Sim.pure _
          | with_reducible apply he
          | with_reducible apply hes
          | with_reducible refine Sim.bind ?_ (fun _ => ?_))
    · intro f vs
      simp only [callFunc]
      split
      · exact Sim.throw _
      · split
        · exact Sim.throw _
        · refine Sim.get_bind fun s t hst => Sim.get_bind fun s' t' hst' => ?_
          obtain ⟨hl, _, _⟩ := erase_eq.mp hst
          obtain ⟨_, hu, _⟩ := erase_eq.mp hst'
          simp only [hl, hu]
          refine Sim.bind (Sim.modify fun a b h => ?_) fun _ => ?_
          · rw [erase_eq] at h ⊢; simp only [h, and_self]
          refine Sim.bind (Sim.tryCatch (Sim.bind (hx _) fun _ => Sim.pure _) fun e => ?_) fun _ => ?_
          · cases e <;> simp only <;> first
              | exact Sim.pure _
              | exact Sim.throw _
              | exact Sim.bind (Sim.modify fun a b h => by
                  rw [erase_eq] at h ⊢; simp only [h, and_self]) fun _ => Sim.throw _
          · exact Sim.bind (Sim.modify fun a b h => by
              rw [erase_eq] at h ⊢; simp only [h, and_self]) fun _ => Sim.pure _
    · intro p
      cases p <;> (try simp only [readPlace]) <;>
        repeat' (first
          | with_reducible exact Sim.pure _
          | with_reducible exact sim_getLocal _
          | with_reducible exact sim_fieldOf _ _
          | with_reducible exact sim_elemOf _ _
          | with_reducible apply he
          | with_reducible apply hr
          | with_reducible refine Sim.bind ?_ (fun _ => ?_))
    · intro p v
      cases p <;> (try simp only [writePlace]) <;>
        repeat' (first
          | with_reducible exact Sim.pure _
          | with_reducible exact Sim.throw _
          | with_reducible exact sim_setLocal _ _
          | with_reducible exact sim_fieldOf _ _
          | with_reducible exact sim_setField _ _ _
          | with_reducible exact sim_setElem _ _ _
          | with_reducible apply he
          | with_reducible apply hr
          | with_reducible apply hw
          | with_reducible refine Sim.bind ?_ (fun _ => ?_)
          | with_reducible apply Sim.ite
          | split)
    · intro st
      cases st
      case ret oe => cases oe <;> rw [exec, exec] <;>
          repeat' (first
            | with_reducible exact Sim.pure _
            | with_reducible exact Sim.throw _
            | with_reducible apply he
            | with_reducible refine Sim.bind ?_ (fun _ => ?_))
      case declUninit x =>
        rw [exec, exec]
        exact Sim.modify fun a b h => by rw [erase_eq] at h ⊢; simp only [h, and_self]
      all_goals (try rw [exec, exec]) <;>
        repeat' (first
          | with_reducible exact Sim.pure _
          | with_reducible exact Sim.throw _
          | with_reducible exact sim_setLocal _ _
          | with_reducible exact sim_asBool _
          | with_reducible exact sim_choose _
          | with_reducible exact sim_elements _ _
          | with_reducible exact hL _ _
          | with_reducible apply he
          | with_reducible apply hes
          | with_reducible apply hr
          | with_reducible apply hw
          | with_reducible apply hx
          | with_reducible apply hxs
          | with_reducible apply hfe
          | with_reducible refine Sim.bind ?_ (fun _ => ?_)
          | with_reducible refine Sim.tryCatch ?_ (fun _ => ?_)
          | with_reducible apply Sim.ite
          | split)
    · intro ss
      cases ss <;> (try simp only [execList]) <;>
        repeat' (first
          | with_reducible exact Sim.pure _
          | with_reducible apply hx
          | with_reducible apply hxs
          | with_reducible refine Sim.bind ?_ (fun _ => ?_))
    · intro x vs b
      cases vs <;> (try rw [forEachLoop, forEachLoop]) <;>
        repeat' (first
          | with_reducible exact Sim.pure _
          | with_reducible exact Sim.throw _
          | with_reducible exact sim_setLocal _ _
          | with_reducible apply hx
          | with_reducible apply hfe
          | with_reducible refine Sim.bind ?_ (fun _ => ?_)
          | with_reducible refine Sim.tryCatch ?_ (fun _ => ?_)
          | with_reducible apply Sim.ite
          | split)

theorem St.eq_of_erase {s t : St} (h : s.erase = t.erase) (he : s.events = t.events) : s = t := by
  cases s; cases t; simp only [St.erase, St.mk.injEq] at h he ⊢; exact ⟨h.1, h.2.1, h.2.2.1, he, h.2.2.2.2⟩

/-- A run under libraries that neither read nor write the trace starts and
ends with the same trace, and is otherwise independent of it. -/
theorem exec_shift {P : Program} {L : Lib} (hk : ∀ f args, Keeps (L f args))
    (hs : ∀ f args, Sim (L f args) (L f args)) {n : Nat} {st : Stmt} {o : Nat → Nat} {s s' : St}
    {r : Except Abrupt Unit} (h : runM (exec P L n st) o s = (r, s')) (e : List Event) :
    runM (exec P L n st) o { s with events := e } = (r, { s' with events := e }) := by
  obtain ⟨h1, h2⟩ := (erasure P L L hs n).2.2.2.2.2.1 st o { s with events := e } s rfl
  have hk' := (exec_keeps P L hk n).2.2.2.2.2.1 st o { s with events := e }
  rw [h] at h1 h2
  rcases hr : runM (exec P L n st) o { s with events := e } with ⟨r₁, s₁⟩
  rw [hr] at h1 h2 hk'
  simp only at h1 h2 hk'
  subst h1
  refine Prod.ext rfl (St.eq_of_erase ?_ hk')
  rw [h2]; rfl

/-! Library models agree with themselves up to the trace: the leaves they are built from. -/

theorem sim_stuck {α} (f : String) (args : List Val) : Sim (CxxLib.stuck f args : M α) (CxxLib.stuck f args) :=
  Sim.throw _

macro "sim_leaf" : tactic => `(tactic| repeat' (first
  | exact Sim.pure _
  | exact Sim.throw _
  | exact sim_stuck _ _
  | exact sim_choose _
  | exact sim_permute _ _
  | refine Sim.bind ?_ (fun _ => ?_)
  | apply Sim.ite
  | split))

theorem sim_forIn {α β} (xs : List α) (b : β) (f : α → β → M (ForInStep β))
    (hf : ∀ a b, Sim (f a b) (f a b)) : Sim (forIn xs b f) (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact Sim.pure _
  | cons x xs ih =>
    simp only [List.forIn_cons]
    refine Sim.bind (hf x b) fun r => ?_
    cases r with
    | done b' => exact Sim.pure _
    | yield b' => exact ih b'

end Proofs
