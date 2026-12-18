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

/-! Symbolic execution: one rewrite per construct, saying what running it does
in terms of running its parts. Proofs of translated functions rewrite with
these statement by statement, so the monad is never unfolded and terms stay
the size of the program. -/

@[expose] public section

namespace Proofs
open Cxx

/-- Continue with `k` after a computation that finished normally; anything
abrupt propagates. -/
def andThen {α β} (r : Except Abrupt α × St) (k : α → St → Except Abrupt β × St) :
    Except Abrupt β × St :=
  match r with
  | (.ok a, s') => k a s'
  | (.error e, s') => (.error e, s')

@[simp] theorem andThen_ok {α β} (a : α) (s : St) (k : α → St → Except Abrupt β × St) :
    andThen (.ok a, s) k = k a s := rfl

@[simp] theorem andThen_error {α β} (e : Abrupt) (s : St) (k : α → St → Except Abrupt β × St) :
    andThen (.error e, s) k = (.error e, s) := rfl

theorem runM_bind' {α β} (x : M α) (f : α → M β) (o : Nat → Nat) (s : St) :
    runM (x >>= f) o s = andThen (runM x o s) (fun a s' => runM (f a) o s') := by
  rw [runM_bind]; rfl

section
variable {P : Program} {L : Lib} {n : Nat} {o : Nat → Nat} {s : St}

/-! ## Expressions -/

theorem sym_lit (v : Val) : runM (eval P L (n + 1) (.lit v)) o s = (.ok v, s) := by
  rw [eval]; rfl

theorem sym_var (x : Nat) : runM (eval P L (n + 1) (.var x)) o s = runM (getLocal x) o s := by
  rw [eval]

theorem sym_field (e : Expr) (i : Nat) :
    runM (eval P L (n + 1) (.field e i)) o s =
      andThen (runM (eval P L n e) o s) fun v s' => runM (fieldOf v i) o s' := by
  simp only [eval]; exact runM_bind' _ _ _ _

theorem sym_index (e i : Expr) :
    runM (eval P L (n + 1) (.index e i)) o s =
      andThen (runM (eval P L n e) o s) fun v s₁ =>
        andThen (runM (eval P L n i) o s₁) fun iv s₂ => runM (elemOf v iv) o s₂ := by
  simp only [eval, runM_bind']

theorem sym_conv (k : IntKind) (e : Expr) :
    runM (eval P L (n + 1) (.conv k e)) o s =
      andThen (runM (eval P L n e) o s) fun v s' =>
        match v with
        | .int _ z => (.ok (.int k (convert k z)), s')
        | .bool b => (.ok (.int k (if b then 1 else 0)), s')
        | _ => (.error (.stuck "conversion of a non-integer"), s') := by
  simp only [eval, runM_bind']
  congr 1; funext v s'; cases v <;> rfl

theorem sym_bin (op : BinOp) (e₁ e₂ : Expr) :
    runM (eval P L (n + 1) (.bin op e₁ e₂)) o s =
      andThen (runM (eval P L n e₁) o s) fun a s₁ =>
        andThen (runM (eval P L n e₂) o s₁) fun b s₂ => runM (evalBin op a b) o s₂ := by
  simp only [eval, runM_bind']

theorem sym_cmp (op : CmpOp) (e₁ e₂ : Expr) :
    runM (eval P L (n + 1) (.cmp op e₁ e₂)) o s =
      andThen (runM (eval P L n e₁) o s) fun a s₁ =>
        andThen (runM (eval P L n e₂) o s₁) fun b s₂ => runM (evalCmp op a b) o s₂ := by
  simp only [eval, runM_bind']

theorem runM_ite {α} (c : Prop) [Decidable c] (a b : M α) :
    runM (if c then a else b) o s = if c then runM a o s else runM b o s := by
  split <;> rfl

theorem runM_map {α β} (f : α → β) (x : M α) :
    runM (f <$> x) o s = andThen (runM x o s) fun a s' => (.ok (f a), s') := by
  simp only [runM, Functor.map, ExceptT.map, ExceptT.mk, ExceptT.run, ReaderT.bind, ReaderT.run,
    StateT.bind, bind, pure, ReaderT.pure, StateT.pure]
  rcases ((x o) s) with ⟨r, s'⟩
  rcases r <;> rfl

theorem runM_map_bool (x : M Bool) :
    runM (Val.bool <$> x) o s = andThen (runM x o s) fun b s' => (.ok (.bool b), s') := by
  simp only [runM, Functor.map, ExceptT.map, ExceptT.mk, ExceptT.run, ReaderT.bind, ReaderT.run,
    StateT.bind, bind, pure, ReaderT.pure, StateT.pure]
  rcases ((x o) s) with ⟨r, s'⟩
  rcases r <;> rfl

theorem sym_land (e₁ e₂ : Expr) :
    runM (eval P L (n + 1) (.land e₁ e₂)) o s =
      andThen (runM (eval P L n e₁) o s) fun a s₁ =>
        andThen (runM (asBool a) o s₁) fun b s₂ =>
          if b then
            andThen (runM (eval P L n e₂) o s₂) fun c s₃ =>
              andThen (runM (asBool c) o s₃) fun d s₄ => (.ok (.bool d), s₄)
          else (.ok (.bool false), s₂) := by
  simp only [eval, runM_bind']
  congr 1; funext a s₁; congr 1; funext b s₂
  cases b <;> simp [runM_bind', runM_pure, runM_map_bool]

theorem sym_lor (e₁ e₂ : Expr) :
    runM (eval P L (n + 1) (.lor e₁ e₂)) o s =
      andThen (runM (eval P L n e₁) o s) fun a s₁ =>
        andThen (runM (asBool a) o s₁) fun b s₂ =>
          if b then (.ok (.bool true), s₂)
          else
            andThen (runM (eval P L n e₂) o s₂) fun c s₃ =>
              andThen (runM (asBool c) o s₃) fun d s₄ => (.ok (.bool d), s₄) := by
  simp only [eval, runM_bind']
  congr 1; funext a s₁; congr 1; funext b s₂
  cases b <;> simp [runM_bind', runM_pure, runM_map_bool]

theorem sym_mkRecord (nm : String)
    (fs : List Expr) :
    runM (eval P L (n + 1) (.mkRecord nm fs)) o s =
      andThen (runM (evalList P L n fs) o s) fun vs s' => (.ok (.record nm vs), s') := by
  simp only [eval, runM_bind']; rfl

theorem sym_mkSeq (t : Ty)
    (es : List Expr) :
    runM (eval P L (n + 1) (.mkSeq t es)) o s =
      andThen (runM (evalList P L n es) o s) fun vs s' => (.ok (.seq t vs), s') := by
  simp only [eval, runM_bind']; rfl

theorem sym_mkOpt (t : Ty) (e : Expr) :
    runM (eval P L (n + 1) (.mkOpt t e)) o s =
      andThen (runM (eval P L n e) o s) fun v s' => (.ok (.opt t (some v)), s') := by
  simp only [eval, runM_bind']; rfl

theorem sym_cond (c a b : Expr) :
    runM (eval P L (n + 1) (.cond c a b)) o s =
      andThen (runM (eval P L n c) o s) fun v s₁ =>
        andThen (runM (asBool v) o s₁) fun bv s₂ =>
          if bv then runM (eval P L n a) o s₂ else runM (eval P L n b) o s₂ := by
  simp only [eval, runM_bind']
  congr 1; funext v s₁; congr 1; funext bv s₂
  cases bv <;> rfl

theorem sym_lnot (e : Expr) :
    runM (eval P L (n + 1) (.lnot e)) o s =
      andThen (runM (eval P L n e) o s) fun v s₁ =>
        andThen (runM (asBool v) o s₁) fun b s₂ => (.ok (.bool !b), s₂) := by
  simp only [eval, runM_bind']
  congr 1

theorem sym_call (f : String) (args : List Expr) :
    runM (eval P L (n + 1) (.call f args)) o s =
      andThen (runM (evalList P L n args) o s) fun vs s' => runM (callFunc P L n f vs) o s' := by
  simp only [eval, runM_bind']

theorem sym_lib (f : String) (args : List Expr) :
    runM (eval P L (n + 1) (.lib f args)) o s =
      andThen (runM (evalList P L n args) o s) fun vs s' => runM (L f vs) o s' := by
  simp only [eval, runM_bind']

theorem sym_nil : runM (evalList P L (n + 1) []) o s = (.ok [], s) := by
  rw [evalList]; rfl

theorem sym_cons (e : Expr) (es : List Expr) :
    runM (evalList P L (n + 1) (e :: es)) o s =
      andThen (runM (eval P L n e) o s) fun v s₁ =>
        andThen (runM (evalList P L n es) o s₁) fun vs s₂ => (.ok (v :: vs), s₂) := by
  simp only [evalList, runM_bind']; rfl

/-! ## Places -/

theorem sym_readVar (x : Nat) : runM (readPlace P L (n + 1) (.var x)) o s = runM (getLocal x) o s := by
  rw [readPlace]

theorem sym_readField (p : Place) (i : Nat) :
    runM (readPlace P L (n + 1) (.field p i)) o s =
      andThen (runM (readPlace P L n p) o s) fun v s' => runM (fieldOf v i) o s' := by
  simp only [readPlace]; exact runM_bind' _ _ _ _

theorem sym_readIndex (p : Place) (i : Expr) :
    runM (readPlace P L (n + 1) (.index p i)) o s =
      andThen (runM (readPlace P L n p) o s) fun v s₁ =>
        andThen (runM (eval P L n i) o s₁) fun iv s₂ => runM (elemOf v iv) o s₂ := by
  simp only [readPlace, runM_bind']

theorem sym_writeVar (x : Nat) (v : Val) :
    runM (writePlace P L (n + 1) (.var x) v) o s = runM (setLocal x v) o s := by
  rw [writePlace]

/-- The interpreter's check on a field write: an integer field keeps its kind. -/
def fieldKindOk : Val → Val → Bool
  | .int k _, .int k' _ => k == k'
  | _, _ => true

theorem sym_writeField (p : Place) (i : Nat) (v : Val) :
    runM (writePlace P L (n + 1) (.field p i) v) o s =
      andThen (runM (readPlace P L n p) o s) fun r s₁ =>
        andThen (runM (fieldOf r i) o s₁) fun f s₂ =>
          if fieldKindOk f v then
            andThen (runM (setField r i v) o s₂) fun r' s₃ => runM (writePlace P L n p r') o s₃
          else (.error (.stuck "field assigned an integer of another kind"), s₂) := by
  simp only [writePlace, runM_bind']
  congr 1; funext r s₁; congr 1; funext f s₂
  split
  · rename_i k _ k' _
    by_cases h : k = k'
    · subst h; simp [fieldKindOk, runM_bind']
    · have : (k != k') = true := by simpa using h
      simp [fieldKindOk, h, this, runM_bind', runM_throw]
  · rename_i hne
    have : fieldKindOk f v = true := by
      unfold fieldKindOk; split
      · exact (hne _ _ _ _ rfl rfl).elim
      · rfl
    simp [this, runM_bind']

theorem sym_writeIndex (p : Place) (i : Expr) (v : Val) :
    runM (writePlace P L (n + 1) (.index p i) v) o s =
      andThen (runM (eval P L n i) o s) fun iv s₁ =>
        andThen (runM (readPlace P L n p) o s₁) fun r s₂ =>
          andThen (runM (setElem r iv v) o s₂) fun r' s₃ => runM (writePlace P L n p r') o s₃ := by
  simp only [writePlace, runM_bind']

/-! ## Statements -/

theorem sym_skip : runM (exec P L (n + 1) .skip) o s = (.ok (), s) := by
  rw [exec]; rfl

theorem sym_decl (x : Nat) (e : Expr) :
    runM (exec P L (n + 1) (.decl x e)) o s =
      andThen (runM (eval P L n e) o s) fun v s' => runM (setLocal x v) o s' := by
  simp only [exec]; exact runM_bind' _ _ _ _

theorem sym_assign (p : Place) (e : Expr) :
    runM (exec P L (n + 1) (.assign p e)) o s =
      andThen (runM (eval P L n e) o s) fun v s' => runM (writePlace P L n p v) o s' := by
  simp only [exec, runM_bind']

theorem sym_mutate (p : Place) (f : String) (args : List Expr) :
    runM (exec P L (n + 1) (.mutate p f args)) o s =
      andThen (runM (evalList P L n args) o s) fun vs s₁ =>
        andThen (runM (readPlace P L n p) o s₁) fun old s₂ =>
          andThen (runM (L f (old :: vs)) o s₂) fun new s₃ => runM (writePlace P L n p new) o s₃ := by
  simp only [exec, runM_bind']

theorem sym_evalStmt (e : Expr) :
    runM (exec P L (n + 1) (.eval e)) o s =
      andThen (runM (eval P L n e) o s) fun _ s' => (.ok (), s') := by
  simp only [exec, runM_bind']; rfl

theorem sym_block (ss : List Stmt) :
    runM (exec P L (n + 1) (.block ss)) o s = runM (execList P L n ss) o s := by
  rw [exec]

theorem sym_ite (c : Expr) (t e : Stmt) :
    runM (exec P L (n + 1) (.ite c t e)) o s =
      andThen (runM (eval P L n c) o s) fun v s₁ =>
        andThen (runM (asBool v) o s₁) fun b s₂ =>
          if b then runM (exec P L n t) o s₂ else runM (exec P L n e) o s₂ := by
  simp only [exec, runM_bind']
  congr 1; funext v s₁; congr 1; funext b s₂
  cases b <;> rfl

/-- A `CHECK` whose condition holds. -/
theorem sym_check (c : Expr) :
    runM (exec P L (n + 1) (.check c)) o s =
      andThen (runM (eval P L n c) o s) fun v s₁ =>
        andThen (runM (asBool v) o s₁) fun b s₂ =>
          if b then (.ok (), s₂)
          else andThen (runM (choose 2) o s₂) fun c s₃ =>
            if c = 0 then (.error (.fault "check failed"), s₃) else (.ok (), s₃) := by
  simp only [exec, runM_bind']
  congr 1; funext v s₁; congr 1; funext b s₂
  cases b <;> simp [runM_pure, runM_bind', runM_ite, runM_throw]

theorem sym_forEach (x : Nat) (e : Expr) (b : Stmt) :
    runM (exec P L (n + 1) (.forEach x e b)) o s =
      andThen (runM (eval P L n e) o s) fun v s₁ =>
        andThen (runM (elements n v) o s₁) fun xs s₂ => runM (forEachLoop P L n x xs b) o s₂ := by
  simp only [exec, runM_bind']

theorem sym_elements_seq (t : Ty) (vs : List Val) : runM (elements n (.seq t vs)) o s = (.ok vs, s) := by
  cases n <;> rfl

/-- How `scope` resumes after its cleanup ran (from `s₁`) once its body ended
with `r`: an exception in the cleanup is a crash; otherwise the cleanup's own
abrupt end, else `r`. -/
def scopeResume (r : Except Abrupt Unit) (c : Except Abrupt Unit × St) : Except Abrupt Unit × St :=
  match c with
  | (.ok (), s₂) => (r, s₂)
  | (.error (.exn _), s₂) => (.error (.fault "std::terminate"), s₂)
  | (.error e, s₂) => (.error e, s₂)

/-- The ends after which `scope` runs its cleanup. -/
def scopeExits : Abrupt → Bool
  | .ret _ | .brk | .cont | .exn _ => true
  | _ => false

theorem sym_scope (b c : Stmt) :
    runM (exec P L (n + 1) (.scope b c)) o s =
      match runM (exec P L n b) o s with
      | (.ok (), s₁) => scopeResume (.ok ()) (runM (exec P L n c) o s₁)
      | (.error e, s₁) =>
          if scopeExits e then scopeResume (.error e) (runM (exec P L n c) o s₁) else (.error e, s₁) := by
  simp only [exec, runM_bind', runM_tryCatch]
  rcases runM (exec P L n b) o s with ⟨rb, s₁⟩
  rcases rb with e | u
  · cases e <;> simp [scopeExits, runM_pure, runM_throw, runM_bind', runM_tryCatch, scopeResume] <;>
      (rcases runM (exec P L n c) o s₁ with ⟨rc, s₂⟩; rcases rc with e' | u' <;>
        (try cases e') <;> simp [runM_pure, runM_throw])
  · simp [runM_pure, runM_bind', runM_tryCatch, scopeResume]
    rcases runM (exec P L n c) o s₁ with ⟨rc, s₂⟩; rcases rc with e' | u' <;>
      (try cases e') <;> simp [runM_pure, runM_throw]

theorem sym_cont : runM (exec P L (n + 1) .cont) o s = (.error .cont, s) := by
  rw [exec]; rfl

theorem sym_retSome (e : Expr) :
    runM (exec P L (n + 1) (.ret (some e))) o s =
      andThen (runM (eval P L n e) o s) fun v s' => (.error (.ret v), s') := by
  simp only [exec, runM_bind']; rfl

theorem sym_listNil : runM (execList P L (n + 1) []) o s = (.ok (), s) := by
  rw [execList]; rfl

theorem sym_listCons (x : Stmt) (xs : List Stmt) :
    runM (execList P L (n + 1) (x :: xs)) o s =
      andThen (runM (exec P L n x) o s) fun _ s' => runM (execList P L n xs) o s' := by
  simp only [execList]; exact runM_bind' _ _ _ _

/-! ## Primitive steps -/

theorem sym_getLocal (x : Nat) :
    runM (getLocal x) o s =
      if s.uninit.contains x then (.error (.ub "read of an uninitialised variable"), s)
      else match s.locals.lookup x with
        | some v => (.ok v, s)
        | none => (.error (.stuck s!"unbound local {x}"), s) := by
  simp only [runM, getLocal, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.run, get,
    getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ReaderT.bind,
    ReaderT.run, StateT.bind, StateT.get, pure, ExceptT.pure, ReaderT.pure, StateT.pure,
    Functor.map, StateT.map, throw, throwThe, MonadExceptOf.throw]
  by_cases hu : s.uninit.contains x = true
  · simp only [hu, ite_true]; rfl
  · simp only [hu, Bool.false_eq_true, ite_false]
    cases hl : s.locals.lookup x <;> rfl

theorem sym_setLocal (x : Nat) (v : Val) :
    runM (setLocal x v) o s =
      (.ok (), { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }) :=
  rfl

theorem sym_fieldOf (nm : String) (fs : List Val) (i : Nat) :
    runM (fieldOf (.record nm fs) i) o s =
      match fs[i]? with
      | some f => (.ok f, s)
      | none => (.error (.stuck s!"no field {i}"), s) := by
  cases h : fs[i]? <;> simp only [fieldOf, h] <;> rfl

theorem sym_elemOf (t : Ty) (vs : List Val) (k : IntKind) (z : Int) (h : 0 ≤ z ∧ z.toNat < vs.length) :
    runM (elemOf (.seq t vs) (.int k z)) o s = (.ok vs[z.toNat], s) := by
  simp only [elemOf, runM_bind', asInt, runM_pure, andThen_ok, h, and_self, dite_true]

theorem sym_setField (nm : String) (fs : List Val) (i : Nat) (f : Val) (h : i < fs.length) :
    runM (setField (.record nm fs) i f) o s = (.ok (.record nm (fs.set i f)), s) := by
  simp only [setField, h, ite_true]; rfl

theorem sym_setElem (t : Ty) (vs : List Val) (k : IntKind) (z : Int) (e : Val)
    (h : 0 ≤ z ∧ z.toNat < vs.length) :
    runM (setElem (.seq t vs) (.int k z) e) o s = (.ok (.seq t (vs.set z.toNat e)), s) := by
  simp only [setElem, runM_bind', asInt, runM_pure, andThen_ok, h, and_self, ite_true]

theorem sym_asBool (b : Bool) : runM (asBool (.bool b)) o s = (.ok b, s) := rfl

theorem sym_evalBin (op : BinOp) (k : IntKind) (x y : Int) :
    runM (evalBin op (.int k x) (.int k y)) o s =
      match binop k op x y with
      | some z => (.ok (.int k z), s)
      | none => (.error (.ub s!"{repr op} on {repr k}"), s) := by
  simp only [evalBin, runM_bind', asInt, runM_pure, andThen_ok, bne_self_eq_false, Bool.and_false,
    Bool.false_eq_true, ite_false]
  cases h : binop k op x y <;> rfl

theorem sym_evalCmp (op : CmpOp) (a b : Val) :
    runM (evalCmp op a b) o s =
      match Val.cmp a b with
      | none => (.error (.stuck "comparison of incomparable values"), s)
      | some r => (.ok (.bool (match op with
          | .lt => r == .lt
          | .le => r != .gt
          | .gt => r == .gt
          | .ge => r != .lt
          | .eq => r == .eq
          | .ne => r != .eq)), s) := by
  cases h : Val.cmp a b <;> simp only [evalCmp, h] <;> rfl

end

end Proofs
