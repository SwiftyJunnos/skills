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

/-! Symbolic execution of the Python slice: one rewrite per construct, saying what
running it does in terms of running its parts, on fully run computations
(`runM m s`). Proofs about translated functions rewrite with these statement by
statement, so the monad is never unfolded and terms stay the size of the program.
The C++ counterpart is `Proofs/Sym.lean`. -/

@[expose] public section

namespace Py.Sym
open Py

/-- Running `m` from state `s`. -/
abbrev runM {α} (m : M α) (s : St) : Except Abrupt α × St := (m.run).run s

/-- Continue with `k` after a computation that finished normally; anything abrupt
propagates. -/
def andThen {α β} (r : Except Abrupt α × St) (k : α → St → Except Abrupt β × St) :
    Except Abrupt β × St :=
  match r with
  | (.ok a, s') => k a s'
  | (.error e, s') => (.error e, s')

@[simp] theorem andThen_ok {α β} (a : α) (s : St) (k : α → St → Except Abrupt β × St) :
    andThen (.ok a, s) k = k a s := rfl

@[simp] theorem andThen_error {α β} (e : Abrupt) (s : St) (k : α → St → Except Abrupt β × St) :
    andThen (.error e, s) k = (.error e, s) := rfl

theorem runM_bind {α β} (x : M α) (f : α → M β) (s : St) :
    runM (x >>= f) s = andThen (runM x s) (fun a s' => runM (f a) s') := by
  simp only [runM, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, StateT.bind,
    StateT.run]
  rcases x s with ⟨r, s'⟩
  cases r <;> rfl

@[simp] theorem runM_pure {α} (a : α) (s : St) : runM (pure a : M α) s = (.ok a, s) := rfl

@[simp] theorem runM_throw {α} (e : Abrupt) (s : St) : runM (throw e : M α) s = (.error e, s) := rfl

@[simp] theorem runM_throwExn {α} (c : String) (s : St) :
    runM (throwExn c : M α) s = (.error (.exn c), s) := rfl

theorem runM_tryCatch {α} (x : M α) (h : Abrupt → M α) (s : St) :
    runM (tryCatch x h) s =
      match runM x s with
      | (.ok a, s') => (.ok a, s')
      | (.error e, s') => runM (h e) s' := by
  simp only [runM, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.mk,
    ExceptT.run, bind, StateT.bind, StateT.run, pure, StateT.pure]
  rcases x s with ⟨r, s'⟩
  rcases r <;> rfl

@[simp] theorem runM_map {α β} (f : α → β) (x : M α) (s : St) :
    runM (f <$> x) s = andThen (runM x s) (fun a s' => (.ok (f a), s')) := by
  simp only [runM, Functor.map, ExceptT.map, ExceptT.mk, ExceptT.run, StateT.bind, StateT.run,
    bind, pure, StateT.pure]
  rcases x s with ⟨r, s'⟩
  cases r <;> rfl

/-! ## State primitives -/

@[simp] theorem runM_getLocal (x : Nat) (s : St) :
    runM (getLocal x) s =
      match s.locals.lookup x with
      | some v => (.ok v, s)
      | none => (.error (.exn "UnboundLocalError"), s) := by
  simp only [runM, getLocal, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, get,
    getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, StateT.bind,
    StateT.run, StateT.get, StateT.lift, pure, ExceptT.pure, StateT.pure, Functor.map, StateT.map]
  cases h : s.locals.lookup x <;> rfl

@[simp] theorem runM_setLocal (x : Nat) (v : Val) (s : St) :
    runM (setLocal x v) s = (.ok (), { s with locals := (x, v) :: s.locals.filter (·.1 != x) }) := rfl

@[simp] theorem runM_load (a : Nat) (s : St) :
    runM (load a) s =
      match s.heap[a]? with
      | some vs => (.ok vs, s)
      | none => (.error (.stuck s!"dangling list reference {a}"), s) := by
  simp only [runM, load, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, get,
    getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, StateT.bind,
    StateT.run, StateT.get, StateT.lift, pure, ExceptT.pure, StateT.pure, Functor.map, StateT.map]
  cases h : s.heap[a]? <;> rfl

@[simp] theorem runM_store (a : Nat) (vs : List Val) (s : St) :
    runM (store a vs) s = (.ok (), { s with heap := s.heap.set a vs }) := rfl

@[simp] theorem runM_alloc (vs : List Val) (s : St) :
    runM (alloc vs) s = (.ok (.list s.heap.length), { s with heap := s.heap ++ [vs] }) := rfl

/-! ## Expressions -/

section
variable {P : Program} {n : Nat} {s : St}

theorem sym_const (v : Val) : runM (eval P (n + 1) (.const v)) s = (.ok v, s) := by
  rw [eval]; rfl

theorem sym_var (x : Nat) : runM (eval P (n + 1) (.var x)) s = runM (getLocal x) s := by
  rw [eval]

theorem sym_bin (op : BinOp) (a b : Expr) :
    runM (eval P (n + 1) (.bin op a b)) s =
      andThen (runM (eval P n a) s) fun x s₁ =>
        andThen (runM (eval P n b) s₁) fun y s₂ => runM (evalBin op x y) s₂ := by
  simp only [eval, runM_bind]

theorem sym_cmp (op : CmpOp) (a b : Expr) :
    runM (eval P (n + 1) (.cmp op a b)) s =
      andThen (runM (eval P n a) s) fun x s₁ =>
        andThen (runM (eval P n b) s₁) fun y s₂ => runM (evalCmp n op x y) s₂ := by
  simp only [eval, runM_bind]

theorem sym_ifExp (c a b : Expr) :
    runM (eval P (n + 1) (.ifExp c a b)) s =
      andThen (runM (eval P n c) s) fun v s₁ =>
        andThen (runM (truthy v) s₁) fun t s₂ =>
          if t then runM (eval P n a) s₂ else runM (eval P n b) s₂ := by
  simp only [eval, runM_bind]
  congr 1; funext v s₁; congr 1; funext t s₂; cases t <;> rfl

theorem sym_mkList (es : List Expr) :
    runM (eval P (n + 1) (.mkList es)) s =
      andThen (runM (evalList P n es) s) fun vs s₁ => runM (alloc vs) s₁ := by
  simp only [eval, runM_bind]

theorem sym_mkTuple (es : List Expr) :
    runM (eval P (n + 1) (.mkTuple es)) s =
      andThen (runM (evalList P n es) s) fun vs s₁ => (.ok (.tuple vs), s₁) := by
  simp only [eval, runM_bind]; rfl

theorem sym_slice (e : Expr) (lo hi : Option Expr) :
    runM (eval P (n + 1) (.slice e lo hi)) s =
      andThen (runM (eval P n e) s) fun v s₁ =>
        andThen (runM (evalOpt P n lo) s₁) fun l s₂ =>
          andThen (runM (evalOpt P n hi) s₂) fun h s₃ =>
            andThen (runM (asBound l) s₃) fun l' s₄ =>
              andThen (runM (asBound h) s₄) fun h' s₅ => runM (slice v l' h') s₅ := by
  simp only [eval, runM_bind]

theorem sym_call (f : String) (args : List Expr) :
    runM (eval P (n + 1) (.call f args)) s =
      andThen (runM (evalList P n args) s) fun vs s₁ => runM (callFunc P n f vs) s₁ := by
  simp only [eval, runM_bind]

theorem sym_builtin (f : String) (args : List Expr) :
    runM (eval P (n + 1) (.builtin f args)) s =
      andThen (runM (evalList P n args) s) fun vs s₁ => runM (builtin n f vs) s₁ := by
  simp only [eval, runM_bind]

theorem sym_optNone : runM (evalOpt P (n + 1) none) s = (.ok none, s) := by
  rw [evalOpt]; rfl

theorem sym_optSome (e : Expr) :
    runM (evalOpt P (n + 1) (some e)) s =
      andThen (runM (eval P n e) s) fun v s₁ => (.ok (some v), s₁) := by
  simp only [evalOpt, runM_bind]; rfl

theorem sym_nil : runM (evalList P (n + 1) []) s = (.ok [], s) := by
  rw [evalList]; rfl

theorem sym_cons (e : Expr) (es : List Expr) :
    runM (evalList P (n + 1) (e :: es)) s =
      andThen (runM (eval P n e) s) fun v s₁ =>
        andThen (runM (evalList P n es) s₁) fun vs s₂ => (.ok (v :: vs), s₂) := by
  simp only [evalList, runM_bind]; rfl

/-! ## Statements -/

theorem sym_expr (e : Expr) :
    runM (exec P (n + 1) (.expr e)) s = andThen (runM (eval P n e) s) fun _ s₁ => (.ok (), s₁) := by
  simp only [exec, runM_bind]; rfl

theorem sym_assign (t : Target) (e : Expr) :
    runM (exec P (n + 1) (.assign t e)) s =
      andThen (runM (eval P n e) s) fun v s₁ => runM (assignTo P n t v) s₁ := by
  simp only [exec, runM_bind]

theorem sym_augAdd (x : Nat) (e : Expr) :
    runM (exec P (n + 1) (.augAdd x e)) s =
      andThen (runM (getLocal x) s) fun old s₁ =>
        andThen (runM (eval P n e) s₁) fun v s₂ =>
          match old with
          | .list a =>
              andThen (runM (elems? v) s₂) fun ovs s₃ =>
                match ovs with
                | none => (.error (.exn "TypeError"), s₃)
                | some vs => andThen (runM (load a) s₃) fun cur s₄ => runM (store a (cur ++ vs)) s₄
          | _ => andThen (runM (evalBin .add old v) s₂) fun r s₃ => runM (setLocal x r) s₃ := by
  simp only [exec, runM_bind]
  congr 1; funext old s₁; congr 1; funext v s₂
  cases old <;> simp only [runM_bind] <;> try rfl
  congr 1; funext ovs s₃; cases ovs <;> simp [runM_bind]

theorem sym_block (ss : List Stmt) :
    runM (exec P (n + 1) (.block ss)) s = runM (execList P n ss) s := by
  rw [exec]

theorem sym_ite (c : Expr) (t e : Stmt) :
    runM (exec P (n + 1) (.ite c t e)) s =
      andThen (runM (eval P n c) s) fun v s₁ =>
        andThen (runM (truthy v) s₁) fun b s₂ =>
          if b then runM (exec P n t) s₂ else runM (exec P n e) s₂ := by
  simp only [exec, runM_bind]
  congr 1; funext v s₁; congr 1; funext b s₂; cases b <;> rfl

/-- One iteration of `while`: the condition, then (if true) the body, whose `break`
ends the loop, `continue` or normal end re-enter it, and anything else propagates. -/
theorem sym_while (c : Expr) (body : Stmt) :
    runM (exec P (n + 1) (.while c body)) s =
      andThen (runM (eval P n c) s) fun v s₁ =>
        andThen (runM (truthy v) s₁) fun b s₂ =>
          if b then
            match runM (exec P n body) s₂ with
            | (.ok (), s₃) => runM (exec P n (.while c body)) s₃
            | (.error .cont, s₃) => runM (exec P n (.while c body)) s₃
            | (.error .brk, s₃) => (.ok (), s₃)
            | (.error e, s₃) => (.error e, s₃)
          else (.ok (), s₂) := by
  simp only [exec, runM_bind]
  congr 1; funext v s₁; congr 1; funext b s₂
  cases b
  · rfl
  · simp only [ite_true, runM_bind, runM_tryCatch]
    rcases runM (exec P n body) s₂ with ⟨r, s₃⟩
    rcases r with e | u
    · cases e <;> simp [andThen]
    · simp [andThen]

theorem sym_ret (e : Expr) :
    runM (exec P (n + 1) (.ret (some e))) s =
      andThen (runM (eval P n e) s) fun v s₁ => (.error (.ret v), s₁) := by
  simp only [exec, runM_bind]; rfl

theorem sym_raise (cls : String) (args : List Expr) :
    runM (exec P (n + 1) (.raise cls args)) s =
      andThen (runM (evalList P n args) s) fun _ s₁ => (.error (.exn cls), s₁) := by
  simp only [exec, runM_bind]; rfl

theorem sym_execNil : runM (execList P (n + 1) []) s = (.ok (), s) := by
  rw [execList]; rfl

theorem sym_execCons (st : Stmt) (ss : List Stmt) :
    runM (execList P (n + 1) (st :: ss)) s =
      andThen (runM (exec P n st) s) fun _ s₁ => runM (execList P n ss) s₁ := by
  simp only [execList, runM_bind]

theorem sym_assignVar (x : Nat) (v : Val) :
    runM (assignTo P (n + 1) (.var x) v) s = runM (setLocal x v) s := by
  rw [assignTo]

theorem sym_assignTuple (ts : List Target) (v : Val) :
    runM (assignTo P (n + 1) (.tuple ts) v) s =
      andThen (runM (elems? v) s) fun ovs s₁ =>
        match ovs with
        | none => (.error (.exn "TypeError"), s₁)
        | some vs =>
            if vs.length != ts.length then (.error (.exn "ValueError"), s₁)
            else runM (assignList P n ts vs) s₁ := by
  simp only [assignTo, runM_bind]
  congr 1; funext ovs s₁
  cases ovs with
  | none => rfl
  | some vs =>
    by_cases h : (vs.length != ts.length) = true
    · simp [h, runM_bind]
    · simp only [Bool.not_eq_true] at h; simp [h, runM_bind]

theorem sym_assignCons (t : Target) (ts : List Target) (v : Val) (vs : List Val) :
    runM (assignList P (n + 1) (t :: ts) (v :: vs)) s =
      andThen (runM (assignTo P n t v) s) fun _ s₁ => runM (assignList P n ts vs) s₁ := by
  simp only [assignList, runM_bind]

theorem sym_assignNil : runM (assignList P (n + 1) [] []) s = (.ok (), s) := rfl

/-- A call of a function whose body returns `v`, below the call-depth limit: the
body runs one level deeper with the parameters bound; the result is `v`, with the
caller's locals and depth restored and the body's heap kept. -/
theorem callFunc_ret {f : String} {vs : List Val} {fn : Func} {v : Val} {s' : St}
    (hlook : P.lookup f = some fn) (hlen : fn.params.length = vs.length)
    (hd : s.depth < callDepthLimit)
    (hbody : runM (exec P n fn.body) { s with locals := fn.params.zip vs, depth := s.depth + 1 }
      = (.error (.ret v), s')) :
    runM (callFunc P (n + 1) f vs) s = (.ok v, { s' with locals := s.locals, depth := s.depth }) := by
  have hl : (fn.params.length != vs.length) = false := by simp [hlen]
  have hd' : decide (s.depth ≥ callDepthLimit) = false := by simp; omega
  simp only [runM] at hbody ⊢
  simp only [callFunc, hlook, hl, Bool.false_eq_true, ite_false]
  simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, modify, modifyGet,
    MonadStateOf.modifyGet, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    pure, ExceptT.pure, StateT.bind, StateT.run, StateT.get, StateT.modifyGet, StateT.pure,
    StateT.lift, Functor.map, StateT.map] at hbody ⊢
  have hge : ¬ (s.depth ≥ callDepthLimit) := by omega
  simp only [hge, ite_false]
  simp only [StateT.bind, StateT.map, StateT.modifyGet, ExceptT.bindCont, StateT.pure, pure, bind]
  simp only [hbody]
  rfl

/-- A call whose body raises a Python exception, below the call-depth limit: it
propagates (the caller's locals and depth are not restored: nothing in the slice
catches an exception, so no caller observes them). -/
theorem callFunc_exn {f : String} {vs : List Val} {fn : Func} {c : String} {s' : St}
    (hlook : P.lookup f = some fn) (hlen : fn.params.length = vs.length)
    (hd : s.depth < callDepthLimit)
    (hbody : runM (exec P n fn.body) { s with locals := fn.params.zip vs, depth := s.depth + 1 }
      = (.error (.exn c), s')) :
    runM (callFunc P (n + 1) f vs) s = (.error (.exn c), s') := by
  have hl : (fn.params.length != vs.length) = false := by simp [hlen]
  simp only [runM] at hbody ⊢
  simp only [callFunc, hlook, hl, Bool.false_eq_true, ite_false]
  simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, modify, modifyGet,
    MonadStateOf.modifyGet, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    pure, ExceptT.pure, StateT.bind, StateT.run, StateT.get, StateT.modifyGet, StateT.pure,
    StateT.lift, Functor.map, StateT.map] at hbody ⊢
  have hge : ¬ (s.depth ≥ callDepthLimit) := by omega
  simp only [hge, ite_false]
  simp only [StateT.bind, StateT.map, StateT.modifyGet, ExceptT.bindCont, StateT.pure, pure, bind]
  simp only [hbody]
  rfl

/-- `callFunc_ret` up to the body's final locals and depth, which the caller never
sees: a body that returns `v` with heap `h'`. -/
theorem callFunc_ret_heap {f : String} {vs : List Val} {fn : Func} {v : Val} {h' : Heap}
    (hlook : P.lookup f = some fn) (hlen : fn.params.length = vs.length)
    (hd : s.depth < callDepthLimit)
    (hbody : ∃ ls dp, runM (exec P n fn.body) { s with locals := fn.params.zip vs, depth := s.depth + 1 }
      = (.error (.ret v), { locals := ls, heap := h', depth := dp })) :
    runM (callFunc P (n + 1) f vs) s = (.ok v, { s with heap := h' }) := by
  obtain ⟨ls, dp, hb⟩ := hbody
  rw [callFunc_ret hlook hlen hd hb]

end

end Py.Sym
