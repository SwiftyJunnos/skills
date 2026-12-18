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

/-!
# Environment functions

A call `.lib "env::NAME" args` goes to a function outside the translated
program (`slice.json` `environment`). Its model is an `EnvFn`: from the
arguments, an `EnvM` computation, which can make nondeterministic choices
(the oracle's, numbered with the interpreter's own) and then returns a value,
throws a C++ exception or crashes. It has no access to the interpreter's state,
so it can neither read nor write the caller's locals, `uninit` or the ghost
trace, nor `return`, `break` or `continue` in the caller: what a C++ function
called by value can do. Reference parameters are the frontend's business: a
translated function's is its explicit copy-out (`x = f(x, ...)`), and an
environment call that binds a non-const reference is rejected.

`callEnv` makes the call as the interpreter does: it runs the model from the
current choice point, records a designated call in the ghost trace, and returns
the model's value or ends as the model ended. `Proofs.Env` states the
consequences.
-/

@[expose] public section

namespace Cxx

/-- How an environment function ends other than by returning. -/
inductive EnvEnd where
  /-- A C++ exception (`what`: its type tag; `nonstd T` for a type that does not
  derive from `std::exception`, anything else for one that does, `exnStd`). -/
  | exn (what : String)
  /-- A crash: `abort`, `exit`, a failed check. -/
  | fault (what : String)
  deriving Repr, BEq, Inhabited

def EnvEnd.toAbrupt : EnvEnd → Abrupt
  | .exn w => .exn w
  | .fault w => .fault w

/-- An environment function's computation: a value, an abrupt end, or a choice
among `n > 0` alternatives followed by the rest. -/
inductive EnvM (α : Type) where
  | pure (a : α)
  | stop (e : EnvEnd)
  | choice (n : Nat) (k : Nat → EnvM α)

namespace EnvM

def bind {α β} : EnvM α → (α → EnvM β) → EnvM β
  | pure a, f => f a
  | stop e, _ => stop e
  | choice n k, f => choice n fun i => bind (k i) f

def tryCatch {α} : EnvM α → (EnvEnd → EnvM α) → EnvM α
  | pure a, _ => pure a
  | stop e, h => h e
  | choice n k, h => choice n fun i => tryCatch (k i) h

instance : Monad EnvM where
  pure := pure
  bind := bind

instance : MonadExceptOf EnvEnd EnvM where
  throw := stop
  tryCatch := tryCatch

/-- A nondeterministic choice among `n > 0` alternatives. -/
def choose (n : Nat) : EnvM Nat := choice n pure

/-- The run from choice point `tick` under `oracle`: the end, and the next
choice point. Choice `t` among `n` is `oracle t % n`, as for `Cxx.choose`. -/
def run {α} : EnvM α → (Nat → Nat) → Nat → Except EnvEnd α × Nat
  | pure a, _, t => (.ok a, t)
  | stop e, _, t => (.error e, t)
  | choice n k, o, t => run (k (o t % n)) o (t + 1)

end EnvM

/-- The model of one environment function. -/
abbrev EnvFn := List Val → EnvM Val

/-- An environment: a model per function, keyed by the name after `env::`, and
the designated functions, whose calls are recorded in the ghost trace
(`slice.json` `"event": true`; a translated module's `events`). -/
structure Env where
  fns : String → EnvFn
  designated : List String := []

/-- An environment whose calls are not recorded. -/
instance : Coe (String → EnvFn) Env := ⟨fun fns => { fns }⟩

/-- What a call of `f` on `args` that ended in `r` adds to the trace: the event
if `f` is designated (its result `none` if the call ended abruptly), else
nothing. -/
def Env.events (E : Env) (f : String) (args : List Val) (r : Except EnvEnd Val) : List Event :=
  if E.designated.contains f then [⟨f, args, r.toOption⟩] else []

/-- An environment call: the model of `f` runs on `args` from the current
choice point; the state changes only in the choice points consumed and the
call's event. -/
def callEnv (E : Env) (f : String) (args : List Val) : M Val := do
  let s ← get
  let (r, tick) := (E.fns f args).run (← read) s.tick
  set { s with tick, events := s.events ++ E.events f args r }
  match r with
  | .ok v => pure v
  | .error e => throw e.toAbrupt

end Cxx
