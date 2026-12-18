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

public import Proofs.Total
public import Proofs.Erasure
public import Core.Events

/-! Environment calls (`Core.Env`): what a call can do to the caller, proved
once for every environment. `callEnv_run` is the whole story: the call ends as
its model ends, and the state changes only in the choice points consumed and
the designated event. Everything else follows: the caller's locals and
`uninit` are untouched (`callEnv_locals`, `callEnv_uninit`), the trace grows by
the call's event only (`callEnv_events`), no `return`, `break`, `continue`,
undefined behaviour, `stuck` or fuel exhaustion comes out of a call
(`callEnv_ends`), so the hypotheses the library-generic theorems take of a
library key hold of every environment key (`nr_callEnv`, `nb_callEnv`,
`kl_callEnv`, `keeps_callEnv`, `sim_callEnv`, ...). -/

@[expose] public section

namespace Proofs
open Cxx

/-- **An environment call**, run: the model's end, and the caller's state with
only the choice counter advanced and the call's event appended. -/
theorem callEnv_run (E : Env) (f : String) (args : List Val) (o : Nat → Nat) (s : St) :
    runM (callEnv E f args) o s =
      (((E.fns f args).run o s.tick).1.mapError EnvEnd.toAbrupt,
        { s with tick := ((E.fns f args).run o s.tick).2,
                 events := s.events ++ E.events f args ((E.fns f args).run o s.tick).1 }) := by
  rcases h : (E.fns f args).run o s.tick with ⟨r, t⟩
  cases r <;> simp [callEnv, runM, h, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    ExceptT.run, ReaderT.bind, ReaderT.run, StateT.bind, get, getThe, MonadStateOf.get, liftM,
    monadLift, MonadLift.monadLift, ExceptT.lift, StateT.get, read, readThe, MonadReaderOf.read,
    ReaderT.read, set, MonadStateOf.set, StateT.set, pure, ExceptT.pure, ReaderT.pure, StateT.pure,
    throw, throwThe, MonadExceptOf.throw, Except.mapError, Functor.map, StateT.map]

theorem callEnv_locals (E : Env) (f : String) (args : List Val) (o : Nat → Nat) (s : St) :
    (runM (callEnv E f args) o s).2.locals = s.locals := by
  rw [callEnv_run]

theorem callEnv_uninit (E : Env) (f : String) (args : List Val) (o : Nat → Nat) (s : St) :
    (runM (callEnv E f args) o s).2.uninit = s.uninit := by
  rw [callEnv_run]

theorem callEnv_events (E : Env) (f : String) (args : List Val) (o : Nat → Nat) (s : St) :
    (runM (callEnv E f args) o s).2.events =
      s.events ++ E.events f args ((E.fns f args).run o s.tick).1 := by
  rw [callEnv_run]

/-- A designated call appends exactly its event. -/
theorem Env.events_designated {E : Env} {f : String} (h : E.designated.contains f = true)
    (args : List Val) (r : Except EnvEnd Val) : E.events f args r = [⟨f, args, r.toOption⟩] := by
  unfold Env.events; split <;> simp_all

/-- Any other call appends nothing. -/
theorem Env.events_other {E : Env} {f : String} (h : E.designated.contains f = false)
    (args : List Val) (r : Except EnvEnd Val) : E.events f args r = [] := by
  unfold Env.events; split <;> simp_all

/-- A call returns a value, throws a C++ exception or crashes; nothing else. -/
theorem callEnv_ends (E : Env) (f : String) (args : List Val) (o : Nat → Nat) (s : St) :
    (∃ v, (runM (callEnv E f args) o s).1 = .ok v) ∨
      (∃ w, (runM (callEnv E f args) o s).1 = .error (.exn w)) ∨
      (∃ w, (runM (callEnv E f args) o s).1 = .error (.fault w)) := by
  rw [callEnv_run]
  rcases (E.fns f args).run o s.tick with ⟨(e | v), t⟩
  · cases e <;> simp [Except.mapError, EnvEnd.toAbrupt]
  · simp [Except.mapError]

theorem nr_callEnv (E : Env) (f : String) (args : List Val) : NR (callEnv E f args) := by
  intro o s w h
  rcases callEnv_ends E f args o s with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] at h <;> simp at h

theorem nb_callEnv (E : Env) (f : String) (args : List Val) : NB (callEnv E f args) := by
  intro o s
  rcases callEnv_ends E f args o s with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] <;> simp

theorem kl_callEnv (E : Env) (f : String) (args : List Val) : KL (callEnv E f args) := by
  intro o s v s' h
  have hl := callEnv_locals E f args o s
  have hu := callEnv_uninit E f args o s
  rw [h] at hl hu
  exact ⟨hl, hu⟩

theorem fr_callEnv (x : Nat) (E : Env) (f : String) (args : List Val) : Fr x (callEnv E f args) :=
  Fr.of (kl_callEnv E f args) (nb_callEnv E f args)

theorem ue_callEnv (E : Env) (f : String) (args : List Val) : Ue (callEnv E f args) :=
  Ue.of (kl_callEnv E f args) (nb_callEnv E f args)

theorem noUB_callEnv (E : Env) (f : String) (args : List Val) (o : Nat → Nat) (s : St) :
    NoUB (runM (callEnv E f args) o s).1 := by
  rcases callEnv_ends E f args o s with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h']
  · exact NoUB.ok _
  · exact NoUB.exn _
  · exact NoUB.fault _

theorem fin_callEnv (E : Env) (f : String) (args : List Val) (o : Nat → Nat) (s : St) :
    Fin (runM (callEnv E f args) o s) := by
  refine ⟨?_, noUB_callEnv E f args o s⟩
  unfold Done
  rcases callEnv_ends E f args o s with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] <;> simp

/-- A call of an undesignated function leaves the trace alone. -/
theorem keeps_callEnv {E : Env} {f : String} (h : E.designated.contains f = false) (args : List Val) :
    Keeps (callEnv E f args) := by
  intro o s
  rw [callEnv_events, Env.events_other h, List.append_nil]

/-- No environment call reads the trace, and two environments with the same
functions differ at most in the trace, whatever they designate. -/
theorem sim_callEnv {E E' : Env} (h : E.fns = E'.fns) (f : String) (args : List Val) :
    Sim (callEnv E f args) (callEnv E' f args) := by
  intro o s t hst
  obtain ⟨hl, hu, ht, hh⟩ := erase_eq.mp hst
  rw [callEnv_run, callEnv_run, h, ht]
  refine ⟨rfl, ?_⟩
  rw [erase_eq]
  exact ⟨hl, hu, rfl, hh⟩

end Proofs
