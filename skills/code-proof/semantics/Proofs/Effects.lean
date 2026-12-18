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

public import Proofs.Mono
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.CasesM

/-! What a statement can and cannot do, for partial-correctness proofs: inversion
lemmas for runs that finish, `noRet` (no `return` escapes a statement without one),
`noBC` (no `break`/`continue` escapes one without them outside loops), `evalKL`
(expressions leave locals alone) and `frame` (a statement that never writes local
`x` leaves it alone); range-`for` rules that track the elements left or visited. Library calls enter
through a key predicate `k` whose keys are proved to behave. -/

@[expose] public section

-- The combinator tactics run one script over every constructor, so some
-- alternatives never fire in some cases.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Proofs
open Cxx

/-- Two runs of a statement that both finish agree, whatever their fuel. -/
theorem exec_agree (P : Program) (L : Lib) (st : Stmt) (n m : Nat) (o : Nat → Nat) (s : St)
    (hn : Done (runM (exec P L n st) o s)) (hm : Done (runM (exec P L m st) o s)) :
    runM (exec P L n st) o s = runM (exec P L m st) o s := by
  rcases Nat.le_total n m with h | h
  · exact (exec_mono P L st h o s hn).symm
  · exact exec_mono P L st h o s hm

theorem runM_get (o : Nat → Nat) (s : St) : runM (get : M St) o s = (.ok s, s) := rfl

theorem runM_modify (f : St → St) (o : Nat → Nat) (s : St) : runM (modify f : M Unit) o s = (.ok (), f s) := rfl

theorem runM_choose (n : Nat) (o : Nat → Nat) (s : St) :
    runM (choose n) o s = (.ok (o s.tick % n), { s with tick := s.tick + 1 }) := rfl

/-- A call that returns ran its body to a `return` (or, for `unit`, to its end). -/
theorem callFunc_returned {P : Program} {L : Lib} {n : Nat} {f : String} {vs : List Val} {o : Nat → Nat}
    {s : St} {v : Val} {s' : St} (h : runM (callFunc P L n f vs) o s = (.ok v, s')) :
    ∃ m fn s₁, n = m + 1 ∧ P.lookup f = some fn ∧
      (runM (exec P L m fn.body) o { s with locals := fn.params.zip vs, uninit := [] } = (.error (.ret v), s₁) ∨
       (runM (exec P L m fn.body) o { s with locals := fn.params.zip vs, uninit := [] } = (.ok (), s₁) ∧
        v = .unit)) := by
  cases n with
  | zero => simp [callFunc, runM_throw] at h
  | succ m =>
    simp only [callFunc] at h
    cases hl : P.lookup f with
    | none => simp [hl, runM_throw] at h
    | some fn =>
      simp only [hl] at h
      by_cases hlen : (fn.params.length != vs.length) = true
      · simp [hlen, runM_bind, runM_throw] at h
      · simp only [hlen, Bool.false_eq_true, ite_false] at h
        simp only [runM_bind, runM_tryCatch, runM_get, runM_modify] at h
        rcases hb : runM (exec P L m fn.body) o { s with locals := fn.params.zip vs, uninit := [] } with ⟨r, s₁⟩
        refine ⟨m, fn, s₁, rfl, rfl, ?_⟩
        rw [hb] at h
        rcases r with e | u
        · cases e <;> simp [runM_pure, runM_throw, runM_bind, runM_modify] at h
          left; rw [← h.1]; exact hb
        · simp [runM_pure] at h
          right; exact ⟨hb, h.1.symm⟩

theorem execList_cons_inv {P : Program} {L : Lib} {n : Nat} {x : Stmt} {xs : List Stmt} {o : Nat → Nat}
    {s s' : St} {r : Except Abrupt Unit} (h : runM (execList P L n (x :: xs)) o s = (r, s'))
    (hd : Done (r, s')) :
    ∃ m, n = m + 1 ∧ ((∃ e, runM (exec P L m x) o s = (.error e, s') ∧ r = .error e) ∨
      ∃ s₁, runM (exec P L m x) o s = (.ok (), s₁) ∧ runM (execList P L m xs) o s₁ = (r, s')) := by
  cases n with
  | zero => simp [execList, runM_throw] at h; rw [← h.1] at hd; exact absurd rfl hd
  | succ m =>
    refine ⟨m, rfl, ?_⟩
    rw [sym_listCons] at h
    rcases hx : runM (exec P L m x) o s with ⟨rx, s₁⟩
    rw [hx] at h
    rcases rx with e | u
    · left; simp [andThen] at h; exact ⟨e, by rw [← h.2], h.1.symm⟩
    · right; exact ⟨s₁, rfl, h⟩

theorem exec_block_inv {P : Program} {L : Lib} {n : Nat} {ss : List Stmt} {o : Nat → Nat} {s s' : St}
    {r : Except Abrupt Unit} (h : runM (exec P L n (.block ss)) o s = (r, s')) (hd : Done (r, s')) :
    ∃ m, n = m + 1 ∧ runM (execList P L m ss) o s = (r, s') := by
  cases n with
  | zero => simp [exec, runM_throw] at h; rw [← h.1] at hd; exact absurd rfl hd
  | succ m => exact ⟨m, rfl, by rw [sym_block] at h; exact h⟩

/-- A statement whose run at some fuel finishes normally does so at every fuel at which it finishes. -/
theorem exec_det {P : Program} {L : Lib} {st : Stmt} {o : Nat → Nat} {s s₁ s' : St} {N m : Nat}
    {r : Except Abrupt Unit} (hN : runM (exec P L N st) o s = (.ok (), s₁))
    (hm : runM (exec P L m st) o s = (r, s')) (hd : Done (r, s')) : r = .ok () ∧ s' = s₁ := by
  have := exec_agree P L st m N o s (by rw [hm]; exact hd) (by rw [hN]; simp [Done])
  rw [hm, hN] at this
  simp at this
  exact this

/-- A call never lets a `return` escape: the callee's `return` is its result. -/
theorem callFunc_noRet (P : Program) (L : Lib) (n : Nat) (f : String) (vs : List Val) (o : Nat → Nat)
    (s : St) (w : Val) : (runM (callFunc P L n f vs) o s).1 ≠ .error (.ret w) := by
  cases n with
  | zero => simp [callFunc, runM_throw]
  | succ m =>
    simp only [callFunc]
    cases hl : P.lookup f with
    | none => simp [runM_throw]
    | some fn =>
      by_cases hlen : (fn.params.length != vs.length) = true
      · simp [hlen, runM_bind, runM_throw]
      · simp only [hlen, Bool.false_eq_true, ite_false, runM_bind, runM_tryCatch, runM_get, runM_modify]
        rcases hb : runM (exec P L m fn.body) o { s with locals := fn.params.zip vs, uninit := [] } with ⟨r, s₁⟩
        rcases r with e | u
        · cases e <;> simp [runM_pure, runM_throw, runM_bind, runM_modify]
        · simp [runM_pure]

mutual
/-- No `return` statement. -/
def stmtNoRet : Stmt → Bool
  | .ret _ => false
  | .block ss => stmtListNoRet ss
  | .ite _ t e => stmtNoRet t && stmtNoRet e
  | .loop _ b s => stmtNoRet b && stmtNoRet s
  | .doWhile b _ => stmtNoRet b
  | .forEach _ _ b => stmtNoRet b
  | .tryAll b h => stmtNoRet b && stmtNoRet h
  | .tryStd _ b h none => stmtNoRet b && stmtNoRet h
  | .tryStd _ b h (some k) => stmtNoRet b && stmtNoRet h && stmtNoRet k
  | .scope b c => stmtNoRet b && stmtNoRet c
  | _ => true
def stmtListNoRet : List Stmt → Bool
  | [] => true
  | s :: ss => stmtNoRet s && stmtListNoRet ss
end

/-- `x` never ends in a `return`. -/
def NR {α} (x : M α) : Prop := ∀ o s w, (runM x o s).1 ≠ .error (.ret w)

theorem NR.pure {α} (a : α) : NR (pure a : M α) := by intro o s w; simp [runM_pure]

theorem NR.throw {α} {e : Abrupt} (h : ∀ w, e ≠ .ret w) : NR (throw e : M α) := by
  intro o s w; simp [runM_throw]; exact h w

theorem NR.bind {α β} {x : M α} {f : α → M β} (hx : NR x) (hf : ∀ a, NR (f a)) : NR (x >>= f) := by
  intro o s w
  rw [runM_bind']
  rcases hr : runM x o s with ⟨r, s'⟩
  rcases r with e | a
  · simp only [andThen]; intro he
    have he' : e = .ret w := Except.error.inj he
    subst he'; have := hx o s w; rw [hr] at this; exact this rfl
  · exact hf a o s' w

theorem NR.ite {α} {c : Prop} [Decidable c] {a b : M α} (ha : NR a) (hb : NR b) : NR (if c then a else b) := by
  split <;> assumption

theorem NR.tryCatch {α} {x : M α} {h : Abrupt → M α} (hx : NR x) (hh : ∀ e, (∀ w, e ≠ .ret w) → NR (h e)) :
    NR (tryCatch x h) := by
  intro o s w
  rw [runM_tryCatch]
  rcases hr : runM x o s with ⟨r, s'⟩
  rcases r with e | a
  · simp only
    apply hh e
    intro w' he; subst he; have := hx o s w'; rw [hr] at this; exact this rfl
  · simp

theorem nr_choose (k : Nat) : NR (choose k) := by intro o s w; simp [runM_choose]
theorem nr_modify (f : St → St) : NR (modify f : M Unit) := by intro o s w; simp [runM_modify]
theorem nr_get : NR (get : M St) := by intro o s w; simp [runM_get]

macro "nr_tac" : tactic => `(tactic| repeat' (first
  | exact NR.pure _
  | exact nr_get
  | (refine NR.throw ?_; intro w; simp)
  | refine NR.bind ?_ (fun _ => ?_)
  | refine NR.ite ?_ ?_
  | split))

theorem nr_getLocal (x : Nat) : NR (getLocal x) := by unfold getLocal; nr_tac
theorem nr_setLocal (x : Nat) (v : Val) : NR (setLocal x v) := by intro o s w; simp [runM_setLocal]
theorem nr_fieldOf (v : Val) (i : Nat) : NR (fieldOf v i) := by unfold fieldOf; nr_tac
theorem nr_asInt (v : Val) : NR (asInt v) := by unfold asInt; nr_tac
theorem nr_asBool (v : Val) : NR (asBool v) := by unfold asBool; nr_tac
theorem nr_elemOf (v i : Val) : NR (elemOf v i) := by
  unfold elemOf; refine NR.bind (nr_asInt i) (fun _ => ?_); nr_tac
theorem nr_setField (v : Val) (i : Nat) (f : Val) : NR (setField v i f) := by unfold setField; nr_tac
theorem nr_setElem (v i e : Val) : NR (setElem v i e) := by
  unfold setElem; refine NR.bind (nr_asInt i) (fun _ => ?_); nr_tac
theorem nr_evalBin (op : BinOp) (a b : Val) : NR (evalBin op a b) := by
  unfold evalBin; refine NR.bind (nr_asInt a) (fun _ => NR.bind (nr_asInt b) (fun _ => ?_)); nr_tac
theorem nr_evalCmp (op : CmpOp) (a b : Val) : NR (evalCmp op a b) := by unfold evalCmp; nr_tac

theorem nr_permute {α} (n : Nat) : ∀ (xs : List α), NR (permute n xs) := by
  induction n with
  | zero => intro xs; simp only [permute]; exact NR.throw (by simp)
  | succ n ih =>
    intro xs; cases xs with
    | nil => simp only [permute]; exact NR.pure _
    | cons x xs =>
      simp only [permute]
      exact NR.bind (nr_choose _) fun _ => NR.bind (ih _) fun _ => NR.pure _

theorem nr_elements (n : Nat) (v : Val) : NR (elements n v) := by
  cases v <;> simp only [elements] <;> first | exact NR.pure _ | exact nr_permute n _ | exact NR.throw (by simp)

theorem nr_callFunc (P : Program) (L : Lib) (n : Nat) (f : String) (vs : List Val) :
    NR (callFunc P L n f vs) := fun o s w => callFunc_noRet P L n f vs o s w

mutual
/-- Library keys satisfy `k`. -/
def exprK (k : String → Bool) : Cxx.Expr → Bool
  | .lit _ | .var _ => true
  | .field e _ | .conv _ e | .toBool e | .neg e | .bnot e | .lnot e | .mkOpt _ e | .mkField _ _ e => exprK k e
  | .index e i | .bin _ e i | .cmp _ e i | .land e i | .lor e i => exprK k e && exprK k i
  | .cond c a b => exprK k c && exprK k a && exprK k b
  | .mkRecord _ fs | .mkSeq _ fs => exprListK k fs
  | .call _ args => exprListK k args
  | .lib f args => k f && exprListK k args
def exprListK (k : String → Bool) : List Cxx.Expr → Bool
  | [] => true
  | e :: es => exprK k e && exprListK k es
end

def placeK (k : String → Bool) : Cxx.Place → Bool
  | .var _ => true
  | .field p _ => placeK k p
  | .index p i => placeK k p && exprK k i

mutual
/-- Library keys satisfy `k`, and no `return`. -/
def stmtK (k : String → Bool) : Cxx.Stmt → Bool
  | .skip | .declUninit _ | .brk | .cont | .fallOffEnd => true
  | .ret _ => false
  | .decl _ e | .eval e | .check e => exprK k e
  | .assign p e => placeK k p && exprK k e
  | .mutate p f args => placeK k p && k f && exprListK k args
  | .block ss => stmtListK k ss
  | .ite c t e => exprK k c && stmtK k t && stmtK k e
  | .loop c b st => exprK k c && stmtK k b && stmtK k st
  | .doWhile b c => stmtK k b && exprK k c
  | .forEach _ e b => exprK k e && stmtK k b
  | .tryAll b h => stmtK k b && stmtK k h
  | .tryStd _ b h none => stmtK k b && stmtK k h
  | .tryStd _ b h (some c) => stmtK k b && stmtK k h && stmtK k c
  | .scope b c => stmtK k b && stmtK k c
def stmtListK (k : String → Bool) : List Cxx.Stmt → Bool
  | [] => true
  | st :: ss => stmtK k st && stmtListK k ss
end

macro "nr_step" : tactic => `(tactic| repeat' (first
  | with_reducible exact NR.pure _
  | with_reducible exact nr_get
  | with_reducible exact nr_getLocal _
  | with_reducible exact nr_setLocal _ _
  | with_reducible exact nr_fieldOf _ _
  | with_reducible exact nr_asInt _
  | with_reducible exact nr_asBool _
  | with_reducible exact nr_elemOf _ _
  | with_reducible exact nr_setField _ _ _
  | with_reducible exact nr_setElem _ _ _
  | with_reducible exact nr_evalBin _ _ _
  | with_reducible exact nr_evalCmp _ _ _
  | with_reducible exact nr_choose _
  | with_reducible exact nr_modify _
  | with_reducible exact nr_elements _ _
  | with_reducible exact nr_callFunc _ _ _ _ _
  | (refine NR.throw ?_; intro w; simp)
  | with_reducible refine NR.bind ?_ (fun _ => ?_)
  | with_reducible refine NR.ite ?_ ?_
  | (refine NR.tryCatch ?_ (fun e he => ?_); cases e <;>
      first | exact NR.pure _ | exact absurd rfl (he _) | (refine NR.throw ?_; intro w; simp))
  | split))

set_option maxHeartbeats 1000000 in
theorem noRet (P : Program) (L : Lib) (k : String → Bool) (hL : ∀ f, k f = true → ∀ args, NR (L f args)) :
    ∀ n,
    (∀ e, exprK k e = true → NR (eval P L n e)) ∧
    (∀ es, exprListK k es = true → NR (evalList P L n es)) ∧
    (∀ p, placeK k p = true → NR (readPlace P L n p)) ∧
    (∀ p v, placeK k p = true → NR (writePlace P L n p v)) ∧
    (∀ st, stmtK k st = true → NR (exec P L n st)) ∧
    (∀ ss, stmtListK k ss = true → NR (execList P L n ss)) ∧
    (∀ x vs b, stmtK k b = true → NR (forEachLoop P L n x vs b)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      first
      | (simp only [eval]; exact NR.throw (by simp))
      | (simp only [evalList]; exact NR.throw (by simp))
      | (simp only [readPlace]; exact NR.throw (by simp))
      | (simp only [writePlace]; exact NR.throw (by simp))
      | (simp only [exec]; exact NR.throw (by simp))
      | (simp only [execList]; exact NR.throw (by simp))
      | (simp only [forEachLoop]; exact NR.throw (by simp))
  | succ n ih =>
    obtain ⟨he, hes, hr, hw, hx, hxs, hfe⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e h
      cases e <;> simp only [exprK, exprListK, Bool.and_eq_true] at h <;> (try cases_type* And) <;>
        simp only [eval] <;> nr_step <;>
        (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption))
    · intro es h
      cases es <;> simp only [exprListK, Bool.and_eq_true] at h <;> (try cases_type* And) <;>
        simp only [evalList] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
    · intro p h
      cases p <;> simp only [placeK, Bool.and_eq_true] at h <;> (try cases_type* And) <;>
        simp only [readPlace] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
    · intro p v h
      cases p <;> simp only [placeK, Bool.and_eq_true] at h <;> (try cases_type* And) <;>
        simp only [writePlace] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
    · intro st h
      cases st
      case ret oe => simp [stmtK] at h
      case skip => (try simp only [stmtK, exprListK, Bool.and_eq_true] at h); (try cases_type* And); simp only [exec] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
      case decl => (try simp only [stmtK, exprListK, Bool.and_eq_true] at h); (try cases_type* And); simp only [exec] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
      case declUninit => (try simp only [stmtK, exprListK, Bool.and_eq_true] at h); (try cases_type* And); simp only [exec] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
      case assign => (try simp only [stmtK, exprListK, Bool.and_eq_true] at h); (try cases_type* And); simp only [exec] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
      case mutate => (try simp only [stmtK, exprListK, Bool.and_eq_true] at h); (try cases_type* And); simp only [exec] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
      case eval => (try simp only [stmtK, exprListK, Bool.and_eq_true] at h); (try cases_type* And); simp only [exec] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
      case block => (try simp only [stmtK, exprListK, Bool.and_eq_true] at h); (try cases_type* And); simp only [exec] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
      case ite => (try simp only [stmtK, exprListK, Bool.and_eq_true] at h); (try cases_type* And); simp only [exec] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
      case loop c b st =>
        have hloop := h
        simp only [stmtK, Bool.and_eq_true] at h
        obtain ⟨⟨hc, hb⟩, hst⟩ := h
        rw [exec]
        refine NR.bind (he c hc) (fun v => NR.bind (nr_asBool v) (fun bb => NR.ite ?_ (NR.pure _)))
        refine NR.bind (NR.tryCatch (NR.bind (hx b hb) (fun _ => NR.pure _)) ?_)
          (fun r => NR.ite (NR.bind (hx st hst) (fun _ => hx _ hloop)) (NR.pure _))
        intro e he''; cases e <;> (try simp only) <;>
          first | exact absurd rfl (he'' _) | with_reducible exact NR.pure _ | with_reducible exact NR.throw (by simp)
      case doWhile b c =>
        have hloop := h
        simp only [stmtK, Bool.and_eq_true] at h
        obtain ⟨hb, hc⟩ := h
        rw [exec]
        refine NR.bind (NR.tryCatch (NR.bind (hx b hb) (fun _ => NR.pure _)) ?_)
          (fun r => NR.ite (NR.bind (he c hc) (fun v => NR.bind (nr_asBool v) (fun bb =>
            NR.ite (hx _ hloop) (NR.pure _)))) (NR.pure _))
        intro e he''; cases e <;> (try simp only) <;>
          first | exact absurd rfl (he'' _) | with_reducible exact NR.pure _ | with_reducible exact NR.throw (by simp)
      case forEach x e b =>
        simp only [stmtK, Bool.and_eq_true] at h
        obtain ⟨he', hb⟩ := h
        rw [exec]
        exact NR.bind (he e he') (fun v => NR.bind (nr_elements n v) (fun xs => hfe x xs b hb))
      case brk => (try simp only [stmtK, exprListK, Bool.and_eq_true] at h); (try cases_type* And); simp only [exec] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
      case cont => (try simp only [stmtK, exprListK, Bool.and_eq_true] at h); (try cases_type* And); simp only [exec] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
      case fallOffEnd => (try simp only [stmtK, exprListK, Bool.and_eq_true] at h); (try cases_type* And); simp only [exec] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
      case check c =>
        simp only [stmtK] at h
        rw [exec]
        exact NR.bind (he c h) (fun v => NR.bind (nr_asBool v) (fun bb =>
          NR.ite (NR.bind (nr_choose 2) (fun _ => NR.ite (NR.throw (by simp)) (NR.pure _))) (NR.pure _)))
      case tryAll b hh =>
        simp only [stmtK, Bool.and_eq_true] at h
        obtain ⟨hb, hhh⟩ := h
        rw [exec]
        refine NR.tryCatch (hx b hb) (fun e he'' => ?_)
        cases e <;> (try simp only) <;>
          first | exact hx hh hhh | exact absurd rfl (he'' _) | with_reducible exact NR.throw (by simp)
      case tryStd x b hh k =>
        cases k with
        | none =>
          simp only [stmtK, Bool.and_eq_true] at h
          obtain ⟨hb, hhh⟩ := h
          rw [exec]
          refine NR.tryCatch (hx b hb) (fun e he'' => ?_)
          cases e <;> (try simp only) <;>
            first
            | exact NR.ite (NR.bind (nr_setLocal _ _) (fun _ => hx hh hhh)) (NR.throw (by simp))
            | exact absurd rfl (he'' _) | with_reducible exact NR.throw (by simp)
        | some c =>
          simp only [stmtK, Bool.and_eq_true] at h
          obtain ⟨⟨hb, hhh⟩, hc⟩ := h
          rw [exec]
          refine NR.tryCatch (hx b hb) (fun e he'' => ?_)
          cases e <;> (try simp only) <;>
            first
            | exact NR.ite (NR.bind (nr_setLocal _ _) (fun _ => hx hh hhh)) (hx c hc)
            | exact absurd rfl (he'' _) | with_reducible exact NR.throw (by simp)
      case scope b c =>
        simp only [stmtK, Bool.and_eq_true] at h
        obtain ⟨hb, hc⟩ := h
        intro o s w
        rw [sym_scope]
        have nb := hx b hb o s
        have nc := hx c hc
        rcases hrb : runM (exec P L n b) o s with ⟨rb, s₁⟩
        rw [hrb] at nb
        have key : ∀ (r : Except Abrupt Unit), (∀ w', r ≠ .error (.ret w')) →
            (scopeResume r (runM (exec P L n c) o s₁)).1 ≠ .error (.ret w) := by
          intro r hr
          have ncc := nc o s₁ w
          rcases hrc : runM (exec P L n c) o s₁ with ⟨rc, s₂⟩
          rw [hrc] at ncc
          rcases rc with e' | u'
          · cases e' <;> simp [scopeResume] at ncc ⊢ <;> assumption
          · simpa [scopeResume] using hr w
        rcases rb with e | u
        · simp only
          split
          · exact key _ (fun w' => nb w')
          · exact nb w
        · exact key _ (by simp)
    · intro ss h
      cases ss <;> simp only [stmtListK, Bool.and_eq_true] at h <;> (try cases_type* And) <;>
        simp only [execList] <;> nr_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption) | (with_reducible apply hfe <;> assumption) | (with_reducible apply hx; simp only [stmtK, Bool.and_eq_true] <;> tauto))
    · intro x vs b h
      cases vs with
      | nil => rw [forEachLoop]; exact NR.pure _
      | cons v vs =>
        rw [forEachLoop]
        refine NR.bind (nr_setLocal _ _) (fun _ => NR.bind (NR.tryCatch (NR.bind (hx b h) (fun _ => NR.pure _)) ?_)
          (fun r => NR.ite (hfe x _ b h) (NR.pure _)))
        intro e he''; cases e <;> (try simp only) <;>
          first | exact absurd rfl (he'' _) | with_reducible exact NR.pure _ | with_reducible exact NR.throw (by simp)

theorem step_ok {P : Program} {L : Lib} {n : Nat} {x : Stmt} {xs : List Stmt} {o : Nat → Nat} {s s' : St}
    {v : Val} (hnr : ∀ m, NR (exec P L m x)) (h : runM (execList P L n (x :: xs)) o s = (.error (.ret v), s')) :
    ∃ m s₁, n = m + 1 ∧ runM (exec P L m x) o s = (.ok (), s₁) ∧ runM (execList P L m xs) o s₁ = (.error (.ret v), s') := by
  obtain ⟨m, rfl, hc⟩ := execList_cons_inv h (by simp [Done])
  rcases hc with ⟨e, he, hr⟩ | ⟨s₁, h1, h2⟩
  · cases hr; exact absurd (by rw [he]) (hnr m o s v)
  · exact ⟨m, s₁, rfl, h1, h2⟩

theorem ret_var_inv {P : Program} {L : Lib} {n : Nat} {x : Nat} {o : Nat → Nat} {s s' : St} {v : Val}
    (h : runM (exec P L n (.ret (some (.var x)))) o s = (.error (.ret v), s')) :
    s.uninit.contains x = false ∧ s.locals.lookup x = some v := by
  cases n with
  | zero => simp [exec, runM_throw] at h
  | succ m =>
    rw [sym_retSome] at h
    cases m with
    | zero => simp [eval, runM_throw] at h
    | succ k =>
      rw [sym_var, sym_getLocal] at h
      by_cases hu : s.uninit.contains x = true
      · have hu' : x ∈ s.uninit := by simpa using hu
        simp [hu', andThen] at h
      · simp only [hu, Bool.false_eq_true, ite_false] at h
        cases hl : s.locals.lookup x <;> simp [hl, andThen] at h
        exact ⟨by simpa using hu, by rw [h.1]⟩

theorem exec_decl_ok {P : Program} {L : Lib} {n : Nat} {x : Nat} {e : Expr} {o : Nat → Nat} {s s' : St}
    (h : runM (exec P L n (.decl x e)) o s = (.ok (), s')) :
    ∃ m v s₁, n = m + 1 ∧ runM (eval P L m e) o s = (.ok v, s₁) ∧
      s' = { s₁ with locals := (x, v) :: s₁.locals.filter (·.1 != x), uninit := s₁.uninit.erase x } := by
  cases n with
  | zero => simp [exec, runM_throw] at h
  | succ m =>
    rw [sym_decl] at h
    rcases he : runM (eval P L m e) o s with ⟨r, s₁⟩
    rw [he] at h
    rcases r with err | v
    · simp at h
    · simp [sym_setLocal] at h
      exact ⟨m, v, s₁, rfl, he, h.symm⟩

theorem eval_call_ok {P : Program} {L : Lib} {n : Nat} {f : String} {args : List Expr} {o : Nat → Nat}
    {s s' : St} {v : Val} (h : runM (eval P L n (.call f args)) o s = (.ok v, s')) :
    ∃ m vs s₁, n = m + 1 ∧ runM (evalList P L m args) o s = (.ok vs, s₁) ∧
      runM (callFunc P L m f vs) o s₁ = (.ok v, s') := by
  cases n with
  | zero => simp [eval, runM_throw] at h
  | succ m =>
    rw [sym_call] at h
    rcases he : runM (evalList P L m args) o s with ⟨r, s₁⟩
    rw [he] at h
    rcases r with err | vs
    · simp at h
    · exact ⟨m, vs, s₁, rfl, he, h⟩

/-- `x` never ends in `break` or `continue`. -/
def NB {α} (x : M α) : Prop := ∀ o s, (runM x o s).1 ≠ .error .brk ∧ (runM x o s).1 ≠ .error .cont

theorem NB.pure {α} (a : α) : NB (pure a : M α) := by intro o s; simp [runM_pure]

theorem NB.throw {α} {e : Abrupt} (h1 : e ≠ .brk) (h2 : e ≠ .cont) : NB (throw e : M α) := by
  intro o s; simp [runM_throw]; exact ⟨h1, h2⟩

theorem NB.bind {α β} {x : M α} {f : α → M β} (hx : NB x) (hf : ∀ a, NB (f a)) : NB (x >>= f) := by
  intro o s
  rw [runM_bind']
  rcases hr : runM x o s with ⟨r, s'⟩
  rcases r with e | a
  · simp only [andThen]
    have := hx o s; rw [hr] at this
    constructor
    · intro he; have he' : e = .brk := Except.error.inj he; subst he'; exact this.1 rfl
    · intro he; have he' : e = .cont := Except.error.inj he; subst he'; exact this.2 rfl
  · exact hf a o s'

theorem NB.ite {α} {c : Prop} [Decidable c] {a b : M α} (ha : NB a) (hb : NB b) : NB (if c then a else b) := by
  split <;> assumption

theorem NB.tryCatch {α} {x : M α} {h : Abrupt → M α} (hh : ∀ e, NB (h e)) : NB (MonadExcept.tryCatch x h) := by
  intro o s
  rw [runM_tryCatch]
  rcases hr : runM x o s with ⟨r, s'⟩
  rcases r with e | a
  · exact hh e o s'
  · simp

/-- A loop handler: `break` and `continue` are absorbed, everything else rethrown. -/
theorem NB.tryCatch_loop {α} {x : M α} {h : Abrupt → M α} (hx : NB x) (hh : ∀ e, e ≠ .brk → e ≠ .cont → NB (h e)) :
    NB (MonadExcept.tryCatch x h) := by
  intro o s
  rw [runM_tryCatch]
  rcases hr : runM x o s with ⟨r, s'⟩
  rcases r with e | a
  · have := hx o s; rw [hr] at this
    exact hh e (fun h => this.1 (by rw [h])) (fun h => this.2 (by rw [h])) o s'
  · simp

theorem nb_get : NB (get : M St) := by intro o s; simp [runM_get]
theorem nb_choose (k : Nat) : NB (choose k) := by intro o s; simp [runM_choose]
theorem nb_modify (f : St → St) : NB (modify f : M Unit) := by intro o s; simp [runM_modify]

macro "nb_tac" : tactic => `(tactic| repeat' (first
  | exact NB.pure _
  | exact nb_get
  | (refine NB.throw ?_ ?_ <;> simp)
  | refine NB.bind ?_ (fun _ => ?_)
  | refine NB.ite ?_ ?_
  | split))

theorem nb_getLocal (x : Nat) : NB (getLocal x) := by unfold getLocal; nb_tac
theorem nb_setLocal (x : Nat) (v : Val) : NB (setLocal x v) := by intro o s; simp [runM_setLocal]
theorem nb_fieldOf (v : Val) (i : Nat) : NB (fieldOf v i) := by unfold fieldOf; nb_tac
theorem nb_asInt (v : Val) : NB (asInt v) := by unfold asInt; nb_tac
theorem nb_asBool (v : Val) : NB (asBool v) := by unfold asBool; nb_tac
theorem nb_elemOf (v i : Val) : NB (elemOf v i) := by
  unfold elemOf; refine NB.bind (nb_asInt i) (fun _ => ?_); nb_tac
theorem nb_setField (v : Val) (i : Nat) (f : Val) : NB (setField v i f) := by unfold setField; nb_tac
theorem nb_setElem (v i e : Val) : NB (setElem v i e) := by
  unfold setElem; refine NB.bind (nb_asInt i) (fun _ => ?_); nb_tac
theorem nb_evalBin (op : BinOp) (a b : Val) : NB (evalBin op a b) := by
  unfold evalBin; refine NB.bind (nb_asInt a) (fun _ => NB.bind (nb_asInt b) (fun _ => ?_)); nb_tac
theorem nb_evalCmp (op : CmpOp) (a b : Val) : NB (evalCmp op a b) := by unfold evalCmp; nb_tac

theorem nb_permute {α} (n : Nat) : ∀ (xs : List α), NB (permute n xs) := by
  induction n with
  | zero => intro xs; simp only [permute]; exact NB.throw (by simp) (by simp)
  | succ n ih =>
    intro xs; cases xs with
    | nil => simp only [permute]; exact NB.pure _
    | cons x xs =>
      simp only [permute]
      exact NB.bind (nb_choose _) fun _ => NB.bind (ih _) fun _ => NB.pure _

theorem nb_elements (n : Nat) (v : Val) : NB (elements n v) := by
  cases v <;> simp only [elements] <;>
    first | exact NB.pure _ | exact nb_permute n _ | exact NB.throw (by simp) (by simp)

/-- A call turns a callee's `break` or `continue` into `stuck`. -/
theorem nb_callFunc (P : Program) (L : Lib) (n : Nat) (f : String) (vs : List Val) : NB (callFunc P L n f vs) := by
  intro o s
  cases n with
  | zero => simp [callFunc, runM_throw]
  | succ m =>
    simp only [callFunc]
    cases hl : P.lookup f with
    | none => simp [runM_throw]
    | some fn =>
      by_cases hlen : (fn.params.length != vs.length) = true
      · simp [hlen, runM_bind, runM_throw]
      · simp only [hlen, Bool.false_eq_true, ite_false, runM_bind, runM_tryCatch, runM_get, runM_modify]
        rcases hb : runM (exec P L m fn.body) o { s with locals := fn.params.zip vs, uninit := [] } with ⟨r, s₁⟩
        rcases r with e | u
        · cases e <;> simp [runM_pure, runM_throw, runM_bind, runM_modify]
        · simp [runM_pure]

mutual
/-- No `break` or `continue` outside a loop, and library keys satisfy `k` (loop
bodies are free: the loop absorbs their `break` and `continue`). -/
def stmtBC (k : String → Bool) : Cxx.Stmt → Bool
  | .brk | .cont => false
  | .skip | .declUninit _ | .fallOffEnd | .ret none => true
  | .ret (some e) | .decl _ e | .eval e | .check e => exprK k e
  | .assign p e => placeK k p && exprK k e
  | .mutate p f args => placeK k p && k f && exprListK k args
  | .block ss => stmtListBC k ss
  | .ite c t e => exprK k c && stmtBC k t && stmtBC k e
  | .loop c _ st => exprK k c && stmtBC k st
  | .doWhile _ c => exprK k c
  | .forEach _ e _ => exprK k e
  | .tryAll b h => stmtBC k b && stmtBC k h
  | .tryStd _ b h none => stmtBC k b && stmtBC k h
  | .tryStd _ b h (some c) => stmtBC k b && stmtBC k h && stmtBC k c
  | .scope b c => stmtBC k b && stmtBC k c
def stmtListBC (k : String → Bool) : List Cxx.Stmt → Bool
  | [] => true
  | st :: ss => stmtBC k st && stmtListBC k ss
end

macro "nb_step" : tactic => `(tactic| repeat' (first
  | with_reducible exact NB.pure _
  | with_reducible exact nb_get
  | with_reducible exact nb_getLocal _
  | with_reducible exact nb_setLocal _ _
  | with_reducible exact nb_fieldOf _ _
  | with_reducible exact nb_asInt _
  | with_reducible exact nb_asBool _
  | with_reducible exact nb_elemOf _ _
  | with_reducible exact nb_setField _ _ _
  | with_reducible exact nb_setElem _ _ _
  | with_reducible exact nb_evalBin _ _ _
  | with_reducible exact nb_evalCmp _ _ _
  | with_reducible exact nb_choose _
  | with_reducible exact nb_modify _
  | with_reducible exact nb_elements _ _
  | with_reducible exact nb_callFunc _ _ _ _ _
  | (refine NB.throw ?_ ?_ <;> simp)
  | with_reducible refine NB.bind ?_ (fun _ => ?_)
  | with_reducible refine NB.ite ?_ ?_
  | split))

/-- A loop handler absorbs `break`/`continue` and rethrows the rest. -/
theorem loopHandler_nb {α : Type} (a b : α) :
    ∀ e : Abrupt, NB ((fun x => match x with
      | Abrupt.brk => (pure a : M α) | Abrupt.cont => pure b | x => throw x) e) := by
  intro e; cases e <;> simp only <;> first | exact NB.pure _ | exact NB.throw (by simp) (by simp)

theorem noBC (P : Program) (L : Lib) (k : String → Bool) (hL : ∀ f, k f = true → ∀ args, NB (L f args)) :
    ∀ n,
    (∀ e, exprK k e = true → NB (eval P L n e)) ∧
    (∀ es, exprListK k es = true → NB (evalList P L n es)) ∧
    (∀ p, placeK k p = true → NB (readPlace P L n p)) ∧
    (∀ p v, placeK k p = true → NB (writePlace P L n p v)) ∧
    (∀ st, stmtBC k st = true → NB (exec P L n st)) ∧
    (∀ ss, stmtListBC k ss = true → NB (execList P L n ss)) ∧
    (∀ x vs b, NB (forEachLoop P L n x vs b)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      first
      | (simp only [eval]; exact NB.throw (by simp) (by simp))
      | (simp only [evalList]; exact NB.throw (by simp) (by simp))
      | (simp only [readPlace]; exact NB.throw (by simp) (by simp))
      | (simp only [writePlace]; exact NB.throw (by simp) (by simp))
      | (simp only [exec]; exact NB.throw (by simp) (by simp))
      | (simp only [execList]; exact NB.throw (by simp) (by simp))
      | (simp only [forEachLoop]; exact NB.throw (by simp) (by simp))
  | succ n ih =>
    obtain ⟨he, hes, hr, hw, hx, hxs, hfe⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e h
      cases e <;> simp only [exprK, exprListK, Bool.and_eq_true] at h <;> (try cases_type* And) <;>
        simp only [eval] <;> nb_step <;>
        (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption))
    · intro es h
      cases es <;> simp only [exprListK, Bool.and_eq_true] at h <;> (try cases_type* And) <;>
        simp only [evalList] <;> nb_step <;>
        (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption))
    · intro p h
      cases p <;> simp only [placeK, Bool.and_eq_true] at h <;> (try cases_type* And) <;>
        simp only [readPlace] <;> nb_step <;>
        (first | (with_reducible apply he <;> assumption) | (with_reducible apply hr <;> assumption))
    · intro p v h
      cases p <;> simp only [placeK, Bool.and_eq_true] at h <;> (try cases_type* And) <;>
        simp only [writePlace] <;> nb_step <;>
        (first | (with_reducible apply he <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption))
    · intro st h
      cases st
      case brk => simp [stmtBC] at h
      case cont => simp [stmtBC] at h
      case loop c b st =>
        have hloop := h
        simp only [stmtBC, Bool.and_eq_true] at h
        obtain ⟨hc, hst⟩ := h
        rw [exec]
        exact NB.bind (he c hc) (fun v => NB.bind (nb_asBool v) (fun bb => NB.ite
          (NB.bind (NB.tryCatch (loopHandler_nb _ _))
            (fun r => NB.ite (NB.bind (hx st hst) (fun _ => hx _ hloop)) (NB.pure _))) (NB.pure _)))
      case doWhile b c =>
        have hloop := h
        simp only [stmtBC] at h
        rw [exec]
        exact NB.bind (NB.tryCatch (loopHandler_nb _ _)) (fun r => NB.ite (NB.bind (he c h) (fun v =>
          NB.bind (nb_asBool v) (fun bb => NB.ite (hx _ hloop) (NB.pure _)))) (NB.pure _))
      case forEach x e b =>
        simp only [stmtBC] at h
        rw [exec]
        exact NB.bind (he e h) (fun v => NB.bind (nb_elements n v) (fun xs => hfe x xs b))
      case check c =>
        simp only [stmtBC] at h
        rw [exec]
        exact NB.bind (he c h) (fun v => NB.bind (nb_asBool v) (fun bb =>
          NB.ite (NB.bind (nb_choose 2) (fun _ => NB.ite (NB.throw (by simp) (by simp)) (NB.pure _))) (NB.pure _)))
      case tryAll b hh =>
        simp only [stmtBC, Bool.and_eq_true] at h
        obtain ⟨hb, hhh⟩ := h
        rw [exec]
        refine NB.tryCatch_loop (hx b hb) (fun e h1 h2 => ?_)
        cases e <;> first | exact hx hh hhh | exact NB.throw h1 h2
      case tryStd x b hh k =>
        cases k with
        | none =>
          simp only [stmtBC, Bool.and_eq_true] at h
          obtain ⟨hb, hhh⟩ := h
          rw [exec]
          refine NB.tryCatch_loop (hx b hb) (fun e h1 h2 => ?_)
          cases e <;> (try simp only) <;>
            first
            | exact NB.ite (NB.bind (nb_setLocal _ _) (fun _ => hx hh hhh)) (NB.throw (by simp) (by simp))
            | exact NB.throw h1 h2
        | some c =>
          simp only [stmtBC, Bool.and_eq_true] at h
          obtain ⟨⟨hb, hhh⟩, hc⟩ := h
          rw [exec]
          refine NB.tryCatch_loop (hx b hb) (fun e h1 h2 => ?_)
          cases e <;> (try simp only) <;>
            first
            | exact NB.ite (NB.bind (nb_setLocal _ _) (fun _ => hx hh hhh)) (hx c hc)
            | exact NB.throw h1 h2
      case scope b c =>
        simp only [stmtBC, Bool.and_eq_true] at h
        obtain ⟨hb, hc⟩ := h
        intro o s
        rw [sym_scope]
        have nb := hx b hb o s
        have nc := hx c hc
        rcases hrb : runM (exec P L n b) o s with ⟨rb, s₁⟩
        rw [hrb] at nb
        have key : ∀ (r : Except Abrupt Unit), r ≠ .error .brk → r ≠ .error .cont →
            (scopeResume r (runM (exec P L n c) o s₁)).1 ≠ .error .brk ∧
            (scopeResume r (runM (exec P L n c) o s₁)).1 ≠ .error .cont := by
          intro r h1 h2
          have ncc := nc o s₁
          rcases hrc : runM (exec P L n c) o s₁ with ⟨rc, s₂⟩
          rw [hrc] at ncc
          rcases rc with e' | u'
          · cases e' <;> simp [scopeResume] at ncc ⊢ <;> assumption
          · simpa [scopeResume] using And.intro h1 h2
        rcases rb with e | u
        · simp only
          split
          · exact key _ nb.1 nb.2
          · exact nb
        · exact key _ (by simp) (by simp)
      case ret oe =>
        cases oe <;> simp only [stmtBC] at h <;> rw [exec] <;> nb_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption))
      all_goals (try simp only [stmtBC, exprListK, Bool.and_eq_true] at h)
      all_goals (try cases_type* And)
      all_goals (simp only [exec] <;> nb_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption)))
    · intro ss h
      cases ss <;> simp only [stmtListBC, Bool.and_eq_true] at h <;> (try cases_type* And) <;>
        simp only [execList] <;> nb_step <;> (first | (with_reducible apply he <;> assumption) | (with_reducible apply hes <;> assumption) | (with_reducible apply hL <;> assumption) | (with_reducible apply hr <;> assumption) | (with_reducible apply hw <;> assumption) | (with_reducible apply hx <;> assumption) | (with_reducible apply hxs <;> assumption))
    · intro x vs b
      cases vs with
      | nil => rw [forEachLoop]; exact NB.pure _
      | cons v vs =>
        rw [forEachLoop]
        exact NB.bind (nb_setLocal _ _) (fun _ => NB.bind (NB.tryCatch (loopHandler_nb _ _))
          (fun r => NB.ite (hfe x _ b) (NB.pure _)))

/-- A range-`for` whose body never ends in `break` or `continue`: an invariant
indexed by the elements left, taken one step per normal iteration. -/
theorem forEachLoop_partial_list {P : Program} {L : Lib} {x : Nat} {b : Stmt} {o : Nat → Nat}
    (Inv : List Val → St → Prop) (hnb : ∀ n, NB (exec P L n b))
    (hbody : ∀ n v vs s s', Inv (v :: vs) s →
      runM (exec P L n b) o { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }
        = (.ok (), s') → Inv vs s') :
    ∀ n vs s s', Inv vs s → runM (forEachLoop P L n x vs b) o s = (.ok (), s') → Inv [] s' := by
  intro n
  induction n with
  | zero => intro vs s s' _ h; simp [forEachLoop, runM_throw] at h
  | succ n ih =>
    intro vs s s' hs h
    cases vs with
    | nil => simp [forEachLoop, runM_pure] at h; rw [← h]; exact hs
    | cons v vs =>
      simp only [forEachLoop, runM_bind, runM_setLocal, runM_tryCatch] at h
      rcases hr : runM (exec P L n b) o
          { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x } with ⟨r, s₁⟩
      rw [hr] at h
      have hn := hnb n o { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }
      rw [hr] at hn
      rcases r with a | u
      · cases a <;> simp [runM_pure, runM_throw] at h hn
      · simp [runM_pure] at h
        exact ih vs s₁ s' (hbody n v vs s s₁ hs hr) h

/-- A range-`for` over (a sublist of) `vs₀`: an invariant kept by every iteration
that ends normally or in `break`/`continue`, for the elements of `vs₀`. -/
theorem forEachLoop_partial_mem {P : Program} {L : Lib} {x : Nat} {b : Stmt} {o : Nat → Nat}
    (Inv : St → Prop) (vs₀ : List Val)
    (hbody : ∀ n v s r s', v ∈ vs₀ → Inv s →
      runM (exec P L n b) o { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }
        = (r, s') → Normal r → Inv s') :
    ∀ n vs s s', (∀ v ∈ vs, v ∈ vs₀) → Inv s → runM (forEachLoop P L n x vs b) o s = (.ok (), s') → Inv s' := by
  intro n
  induction n with
  | zero => intro vs s s' _ _ h; simp [forEachLoop, runM_throw] at h
  | succ n ih =>
    intro vs s s' hsub hs h
    cases vs with
    | nil => simp [forEachLoop, runM_pure] at h; rw [← h]; exact hs
    | cons v vs =>
      have hv : v ∈ vs₀ := hsub v (by simp)
      have hsub' : ∀ w ∈ vs, w ∈ vs₀ := fun w hw => hsub w (by simp [hw])
      simp only [forEachLoop, runM_bind, runM_setLocal, runM_tryCatch] at h
      rcases hr : runM (exec P L n b) o
          { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x } with ⟨r, s₁⟩
      rw [hr] at h
      rcases r with a | u
      · cases a <;> simp [runM_pure, runM_throw] at h
        · rw [← h]; exact hbody n v s _ s₁ hv hs hr (Or.inr (Or.inl rfl))
        · exact ih vs s₁ s' hsub' (hbody n v s _ s₁ hv hs hr (Or.inr (Or.inr rfl))) h
      · simp [runM_pure, runM_bind] at h
        exact ih vs s₁ s' hsub' (hbody n v s _ s₁ hv hs hr (Or.inl rfl)) h

theorem permute_mem {α} {o : Nat → Nat} : ∀ (n : Nat) (xs ys : List α) (s s' : St),
    runM (permute n xs) o s = (.ok ys, s') → ∀ y ∈ ys, y ∈ xs := by
  intro n
  induction n with
  | zero => intro xs ys s s' h; simp [permute, runM_throw] at h
  | succ n ih =>
    intro xs ys s s' h
    cases xs with
    | nil => simp [permute, runM_pure] at h; rw [← h.1]; simp
    | cons x xs =>
      simp only [permute, runM_bind, runM_choose] at h
      rcases hr : runM (permute n ((x :: xs).eraseIdx (o s.tick % (x :: xs).length % (x :: xs).length))) o
          { s with tick := s.tick + 1 } with ⟨r, s₁⟩
      rw [hr] at h
      rcases r with e | rest
      · simp at h
      · simp [runM_pure] at h
        obtain ⟨rfl, -⟩ := h
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · have hi : o s.tick % (xs.length + 1) < (x :: xs).length := Nat.mod_lt _ (by simp)
          rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
        · exact List.mem_of_mem_eraseIdx (ih _ _ _ _ hr y hy)

def KL {α} (x : M α) : Prop := ∀ o s v s', runM x o s = (.ok v, s') → s'.locals = s.locals ∧ s'.uninit = s.uninit

theorem KL.pure {α} (a : α) : KL (pure a : M α) := by intro o s v s' h; simp [runM_pure] at h; rw [← h.2]; simp

theorem KL.throw {α} (e : Abrupt) : KL (throw e : M α) := by intro o s v s' h; simp [runM_throw] at h

theorem KL.bind {α β} {x : M α} {f : α → M β} (hx : KL x) (hf : ∀ a, KL (f a)) : KL (x >>= f) := by
  intro o s v s' h
  rw [runM_bind'] at h
  rcases hr : runM x o s with ⟨r, s₁⟩
  rw [hr] at h
  rcases r with e | a
  · simp [andThen] at h
  · obtain ⟨h1, h2⟩ := hx o s a s₁ hr
    obtain ⟨h3, h4⟩ := hf a o s₁ v s' h
    exact ⟨h3.trans h1, h4.trans h2⟩

theorem KL.ite {α} {c : Prop} [Decidable c] {a b : M α} (ha : KL a) (hb : KL b) : KL (if c then a else b) := by
  split <;> assumption

theorem kl_get : KL (get : M St) := by intro o s v s' h; simp [runM_get] at h; rw [← h.2]; simp
theorem kl_choose (k : Nat) : KL (choose k) := by intro o s v s' h; simp [runM_choose] at h; rw [← h.2]; simp

macro "kl_tac" : tactic => `(tactic| repeat' (first
  | exact KL.pure _
  | exact KL.throw _
  | exact kl_get
  | refine KL.bind ?_ (fun _ => ?_)
  | refine KL.ite ?_ ?_
  | split))

theorem kl_getLocal (x : Nat) : KL (getLocal x) := by unfold getLocal; kl_tac
theorem kl_fieldOf (v : Val) (i : Nat) : KL (fieldOf v i) := by unfold fieldOf; kl_tac
theorem kl_asInt (v : Val) : KL (asInt v) := by unfold asInt; kl_tac
theorem kl_asBool (v : Val) : KL (asBool v) := by unfold asBool; kl_tac
theorem kl_elemOf (v i : Val) : KL (elemOf v i) := by
  unfold elemOf; refine KL.bind (kl_asInt i) (fun _ => ?_); kl_tac
theorem kl_evalBin (op : BinOp) (a b : Val) : KL (evalBin op a b) := by
  unfold evalBin; refine KL.bind (kl_asInt a) (fun _ => KL.bind (kl_asInt b) (fun _ => ?_)); kl_tac
theorem kl_evalCmp (op : CmpOp) (a b : Val) : KL (evalCmp op a b) := by unfold evalCmp; kl_tac
theorem kl_setField (v : Val) (i : Nat) (f : Val) : KL (setField v i f) := by unfold setField; kl_tac
theorem kl_setElem (v i e : Val) : KL (setElem v i e) := by
  unfold setElem; refine KL.bind (kl_asInt i) (fun _ => ?_); kl_tac

/-- A call that returns restores the caller's locals and `uninit`. -/
theorem kl_callFunc (P : Program) (L : Lib) (n : Nat) (f : String) (vs : List Val) : KL (callFunc P L n f vs) := by
  intro o s v s' h
  cases n with
  | zero => simp [callFunc, runM_throw] at h
  | succ m =>
    simp only [callFunc] at h
    cases hl : P.lookup f with
    | none => simp [hl, runM_throw] at h
    | some fn =>
      simp only [hl] at h
      by_cases hlen : (fn.params.length != vs.length) = true
      · simp [hlen, runM_bind, runM_throw] at h
      · simp only [hlen, Bool.false_eq_true, ite_false, runM_bind, runM_tryCatch, runM_get, runM_modify] at h
        rcases hb : runM (exec P L m fn.body) o { s with locals := fn.params.zip vs, uninit := [] } with ⟨r, s₁⟩
        rw [hb] at h
        rcases r with e | u
        · cases e <;> simp [runM_pure, runM_throw, runM_bind, runM_modify] at h <;> rw [← h.2] <;> simp
        · simp [runM_pure] at h; rw [← h.2]; simp

theorem evalKL (P : Program) (L : Lib) (k : String → Bool) (hL : ∀ f, k f = true → ∀ args, KL (L f args)) :
    ∀ n, (∀ e, exprK k e = true → KL (eval P L n e)) ∧ (∀ es, exprListK k es = true → KL (evalList P L n es)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩ <;> intros
    · simp only [eval]; exact KL.throw _
    · simp only [evalList]; exact KL.throw _
  | succ n ih =>
    obtain ⟨he, hes⟩ := ih
    refine ⟨?_, ?_⟩
    · intro e h
      cases e <;> simp only [exprK, exprListK, Bool.and_eq_true] at h <;> (try cases_type* And) <;>
        simp only [eval] <;>
        repeat' (first
          | with_reducible exact KL.pure _
          | with_reducible exact KL.throw _
          | with_reducible exact kl_getLocal _
          | with_reducible exact kl_fieldOf _ _
          | with_reducible exact kl_asInt _
          | with_reducible exact kl_asBool _
          | with_reducible exact kl_elemOf _ _
          | with_reducible exact kl_evalBin _ _ _
          | with_reducible exact kl_evalCmp _ _ _
          | with_reducible exact kl_callFunc _ _ _ _ _
          | (with_reducible apply he <;> assumption)
          | (with_reducible apply hes <;> assumption)
          | (with_reducible apply hL <;> assumption)
          | with_reducible refine KL.bind ?_ (fun _ => ?_)
          | with_reducible refine KL.ite ?_ ?_
          | split)
    · intro es h
      cases es <;> simp only [exprListK, Bool.and_eq_true] at h <;> (try cases_type* And) <;>
        simp only [evalList] <;>
        repeat' (first
          | with_reducible exact KL.pure _
          | with_reducible exact KL.throw _
          | (with_reducible apply he <;> assumption)
          | (with_reducible apply hes <;> assumption)
          | with_reducible refine KL.bind ?_ (fun _ => ?_))

/-! Frame: a statement that never writes local `x` leaves it alone, whenever it
ends normally or in `break`/`continue` (the outcomes a loop absorbs). -/

def Soft {α} : Except Abrupt α → Prop
  | .ok _ => True
  | .error .brk => True
  | .error .cont => True
  | .error _ => False

def Fr {α} (x : Nat) (m : M α) : Prop :=
  ∀ o s r s', runM m o s = (r, s') → Soft r → s'.locals.lookup x = s.locals.lookup x

theorem Fr.of {α} {x : Nat} {m : M α} (hk : KL m) (hn : NB m) : Fr x m := by
  intro o s r s' h hs
  rcases r with e | v
  · have := hn o s; rw [h] at this; cases e <;> simp_all [Soft]
  · rw [(hk o s v s' h).1]

theorem Fr.pure {α} {x : Nat} (a : α) : Fr x (pure a : M α) := Fr.of (KL.pure a) (NB.pure a)

theorem Fr.throw {α} {x : Nat} (e : Abrupt) : Fr x (throw e : M α) := by
  intro o s r s' h _; simp [runM_throw] at h; rw [← h.2]

theorem Fr.bind {α β} {x : Nat} {m : M α} {f : α → M β} (hm : Fr x m) (hf : ∀ a, Fr x (f a)) :
    Fr x (m >>= f) := by
  intro o s r s' h hs
  rw [runM_bind'] at h
  rcases hr : runM m o s with ⟨r1, s1⟩
  rw [hr] at h
  rcases r1 with e | a
  · simp only [andThen, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact hm o s _ _ hr (by cases e <;> simp_all [Soft])
  · simp only [andThen] at h; exact (hf a o s1 r s' h hs).trans (hm o s _ s1 hr trivial)

theorem Fr.ite {α} {x : Nat} {c : Prop} [Decidable c] {a b : M α} (ha : Fr x a) (hb : Fr x b) :
    Fr x (if c then a else b) := by
  split <;> assumption

/-- A handler that absorbs `break`/`continue` and rethrows the rest. -/
def FrH {α} (x : Nat) (h : Abrupt → M α) : Prop :=
  ∀ e o s r s', runM (h e) o s = (r, s') → Soft r → Soft (Except.error e : Except Abrupt α) ∧
    s'.locals.lookup x = s.locals.lookup x

theorem Fr.tryCatch {α} {x : Nat} {m : M α} {h : Abrupt → M α} (hm : Fr x m) (hh : FrH x h) :
    Fr x (MonadExcept.tryCatch m h) := by
  intro o s r s' hr hs
  rw [runM_tryCatch] at hr
  rcases hm' : runM m o s with ⟨r1, s1⟩
  rw [hm'] at hr
  rcases r1 with e | a
  · obtain ⟨he, hl⟩ := hh e o s1 r s' hr hs
    exact hl.trans (hm o s _ s1 hm' he)
  · simp only [Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr; exact hm o s _ _ hm' trivial

theorem loopHandler_fr {α : Type} {x : Nat} (a b : α) :
    FrH x (fun e => match e with | Abrupt.brk => (pure a : M α) | Abrupt.cont => pure b | e => throw e) := by
  intro e o s r s' h hs
  cases e <;> simp [runM_pure, runM_throw, runM_bind, runM_modify] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp_all [Soft]

theorem fr_setLocal {x y : Nat} (v : Val) (h : y ≠ x) : Fr x (setLocal y v) := by
  intro o s r s' hr _
  rw [runM_setLocal] at hr
  simp only [Prod.mk.injEq] at hr; obtain ⟨-, rfl⟩ := hr
  have hxy : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
  simp [List.lookup, hxy, Ne.symm h]

theorem fr_declUninit {x y : Nat} (h : y ≠ x) : Fr x (modify fun s : St =>
    { s with locals := s.locals.filter (·.1 != y), uninit := y :: s.uninit.erase y } : M Unit) := by
  intro o s r s' hr _
  rw [runM_modify] at hr
  simp only [Prod.mk.injEq] at hr; obtain ⟨-, rfl⟩ := hr
  simp [Ne.symm h]

theorem kl_permute {α} (n : Nat) : ∀ (xs : List α), KL (permute n xs) := by
  induction n with
  | zero => intro xs; simp only [permute]; exact KL.throw _
  | succ n ih =>
    intro xs
    cases xs with
    | nil => simp only [permute]; exact KL.pure _
    | cons x xs =>
      simp only [permute]
      exact KL.bind (kl_choose _) (fun _ => KL.bind (ih _) (fun _ => KL.pure _))

theorem kl_elements (n : Nat) (v : Val) : KL (elements n v) := by
  cases v <;> simp only [elements] <;> first | exact KL.pure _ | exact kl_permute n _ | exact KL.throw _

def placeRoot : Cxx.Place → Nat
  | .var y => y
  | .field p _ => placeRoot p
  | .index p _ => placeRoot p

mutual
/-- Library keys satisfy `k`, and local `x` is never written. -/
def stmtW (k : String → Bool) (x : Nat) : Cxx.Stmt → Bool
  | .skip | .brk | .cont | .fallOffEnd | .ret none => true
  | .declUninit y => y != x
  | .decl y e => y != x && exprK k e
  | .ret (some e) | .eval e | .check e => exprK k e
  | .assign p e => placeRoot p != x && placeK k p && exprK k e
  | .mutate p f args => placeRoot p != x && placeK k p && k f && exprListK k args
  | .block ss => stmtListW k x ss
  | .ite c t e => exprK k c && stmtW k x t && stmtW k x e
  | .loop c b st => exprK k c && stmtW k x b && stmtW k x st
  | .doWhile b c => stmtW k x b && exprK k c
  | .forEach y e b => y != x && exprK k e && stmtW k x b
  -- `Fr` constrains normal ends only, and a handler runs after an exception.
  | .tryAll _ _ => false
  | .tryStd _ _ _ _ => false
  | .scope _ _ => false
def stmtListW (k : String → Bool) (x : Nat) : List Cxx.Stmt → Bool
  | [] => true
  | st :: ss => stmtW k x st && stmtListW k x ss
end

theorem kl_readPlace (P : Program) (L : Lib) (k : String → Bool) (hK : ∀ f, k f = true → ∀ args, KL (L f args)) :
    ∀ n p, placeK k p = true → KL (readPlace P L n p) := by
  intro n
  induction n with
  | zero => intro p _; simp only [readPlace]; exact KL.throw _
  | succ n ih =>
    intro p hp
    cases p with
    | var y => simp only [readPlace]; exact kl_getLocal y
    | field p i =>
      simp only [placeK] at hp; simp only [readPlace]
      exact KL.bind (ih p hp) (fun v => kl_fieldOf v i)
    | index p i =>
      simp only [placeK, Bool.and_eq_true] at hp; simp only [readPlace]
      exact KL.bind (ih p hp.1) (fun v => KL.bind ((evalKL P L k hK n).1 i hp.2) (fun iv => kl_elemOf v iv))

macro "fr_step" : tactic => `(tactic| repeat' (first
  | with_reducible exact Fr.pure _
  | with_reducible exact Fr.throw _
  | with_reducible exact Fr.of kl_get nb_get
  | with_reducible exact Fr.of (kl_asBool _) (nb_asBool _)
  | with_reducible exact Fr.of (kl_fieldOf _ _) (nb_fieldOf _ _)
  | with_reducible exact Fr.of (kl_choose _) (nb_choose _)
  | with_reducible exact Fr.of (kl_elements _ _) (nb_elements _ _)
  | with_reducible refine Fr.bind ?_ (fun _ => ?_)
  | with_reducible refine Fr.ite ?_ ?_
  | split))

theorem frame (P : Program) (L : Lib) (k : String → Bool) (hK : ∀ f, k f = true → ∀ args, KL (L f args))
    (hN : ∀ f, k f = true → ∀ args, NB (L f args)) (x : Nat) : ∀ n,
    (∀ p v, placeK k p = true → placeRoot p ≠ x → Fr x (writePlace P L n p v)) ∧
    (∀ st, stmtW k x st = true → Fr x (exec P L n st)) ∧
    (∀ ss, stmtListW k x ss = true → Fr x (execList P L n ss)) ∧
    (∀ y vs b, y ≠ x → stmtW k x b = true → Fr x (forEachLoop P L n y vs b)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros
    · simp only [writePlace]; exact Fr.throw _
    · simp only [exec]; exact Fr.throw _
    · simp only [execList]; exact Fr.throw _
    · simp only [forEachLoop]; exact Fr.throw _
  | succ n ih =>
    obtain ⟨hw, hx, hxs, hfe⟩ := ih
    have he : ∀ e, exprK k e = true → Fr x (eval P L n e) := fun e h =>
      Fr.of ((evalKL P L k hK n).1 e h) ((noBC P L k hN n).1 e h)
    have hes : ∀ es, exprListK k es = true → Fr x (evalList P L n es) := fun es h =>
      Fr.of ((evalKL P L k hK n).2 es h) ((noBC P L k hN n).2.1 es h)
    have hr : ∀ p, placeK k p = true → Fr x (readPlace P L n p) := fun p h =>
      Fr.of (kl_readPlace P L k hK n p h) ((noBC P L k hN n).2.2.1 p h)
    have hlib : ∀ f, k f = true → ∀ args, Fr x (L f args) := fun f h args => Fr.of (hK f h args) (hN f h args)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p v hp hroot
      cases p with
      | var y => simp only [placeRoot] at hroot; simp only [writePlace]; exact fr_setLocal v hroot
      | field p i =>
        simp only [placeK] at hp; simp only [placeRoot] at hroot; simp only [writePlace]
        refine Fr.bind (hr p hp) (fun r => Fr.bind (Fr.of (kl_fieldOf r i) (nb_fieldOf r i)) (fun fv => ?_))
        fr_step
        all_goals first
          | with_reducible exact Fr.of (kl_setField _ _ _) (nb_setField _ _ _)
          | (with_reducible apply hw <;> assumption)
          | (refine Fr.bind (Fr.of (kl_setField _ _ _) (nb_setField _ _ _)) (fun _ => ?_); apply hw <;> assumption)
      | index p i =>
        simp only [placeK, Bool.and_eq_true] at hp; simp only [placeRoot] at hroot; simp only [writePlace]
        exact Fr.bind (he i hp.2) (fun _ => Fr.bind (hr p hp.1) (fun _ =>
          Fr.bind (Fr.of (kl_setElem _ _ _) (nb_setElem _ _ _)) (fun _ => hw p _ hp.1 hroot)))
    · intro st h
      cases st
      case loop c b st =>
        have hloop := h
        simp only [stmtW, Bool.and_eq_true] at h
        obtain ⟨⟨hc, hb⟩, hst⟩ := h
        rw [exec]
        exact Fr.bind (he c hc) (fun v => Fr.bind (Fr.of (kl_asBool v) (nb_asBool v)) (fun bb => Fr.ite
          (Fr.bind (Fr.tryCatch (Fr.bind (hx b hb) (fun _ => Fr.pure _)) (loopHandler_fr _ _))
            (fun r => Fr.ite (Fr.bind (hx st hst) (fun _ => hx _ hloop)) (Fr.pure _))) (Fr.pure _)))
      case doWhile b c =>
        have hloop := h
        simp only [stmtW, Bool.and_eq_true] at h
        obtain ⟨hb, hc⟩ := h
        rw [exec]
        exact Fr.bind (Fr.tryCatch (Fr.bind (hx b hb) (fun _ => Fr.pure _)) (loopHandler_fr _ _))
          (fun r => Fr.ite (Fr.bind (he c hc) (fun v => Fr.bind (Fr.of (kl_asBool v) (nb_asBool v))
            (fun bb => Fr.ite (hx _ hloop) (Fr.pure _)))) (Fr.pure _))
      case forEach y e b =>
        simp only [stmtW, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        obtain ⟨⟨hy, he'⟩, hb⟩ := h
        rw [exec]
        exact Fr.bind (he e he') (fun v => Fr.bind (Fr.of (kl_elements n v) (nb_elements n v))
          (fun xs => hfe y xs b hy hb))
      case decl y e =>
        simp only [stmtW, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        rw [exec]; exact Fr.bind (he e h.2) (fun v => fr_setLocal v h.1)
      case declUninit y =>
        simp only [stmtW, bne_iff_ne, ne_eq] at h
        rw [exec]; exact fr_declUninit h
      case assign p e =>
        simp only [stmtW, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        rw [exec]; exact Fr.bind (he e h.2) (fun v => hw p v h.1.2 h.1.1)
      case mutate p f args =>
        simp only [stmtW, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        obtain ⟨⟨⟨hroot, hp⟩, hf⟩, ha⟩ := h
        rw [exec]
        exact Fr.bind (hes args ha) (fun vs => Fr.bind (hr p hp) (fun old =>
          Fr.bind (hlib f hf _) (fun nv => hw p nv hp hroot)))
      case block ss =>
        simp only [stmtW] at h; rw [exec]; exact hxs ss h
      case ite c t e =>
        simp only [stmtW, Bool.and_eq_true] at h
        obtain ⟨⟨hc, ht⟩, hel⟩ := h
        rw [exec]
        exact Fr.bind (he c hc) (fun v => Fr.bind (Fr.of (kl_asBool v) (nb_asBool v))
          (fun bb => Fr.ite (hx t ht) (hx e hel)))
      case ret oe =>
        cases oe with
        | none => rw [exec]; exact Fr.throw _
        | some e => simp only [stmtW] at h; rw [exec]; exact Fr.bind (he e h) (fun _ => Fr.throw _)
      case eval e => simp only [stmtW] at h; rw [exec]; exact Fr.bind (he e h) (fun _ => Fr.pure _)
      case check c =>
        simp only [stmtW] at h; rw [exec]
        exact Fr.bind (he c h) (fun v => Fr.bind (Fr.of (kl_asBool v) (nb_asBool v)) (fun bb =>
          Fr.ite (Fr.bind (Fr.of (kl_choose 2) (nb_choose 2)) (fun _ => Fr.ite (Fr.throw _) (Fr.pure _))) (Fr.pure _)))
      case tryAll => simp [stmtW] at h
      case tryStd => simp [stmtW] at h
      case scope => simp [stmtW] at h
      all_goals (rw [exec]; first | exact Fr.pure _ | exact Fr.throw _)
    · intro ss h
      cases ss with
      | nil => rw [execList]; exact Fr.pure _
      | cons st ss =>
        simp only [stmtListW, Bool.and_eq_true] at h
        rw [execList]; exact Fr.bind (hx st h.1) (fun _ => hxs ss h.2)
    · intro y vs b hy hb
      cases vs with
      | nil => rw [forEachLoop]; exact Fr.pure _
      | cons v vs =>
        rw [forEachLoop]
        exact Fr.bind (fr_setLocal v hy) (fun _ => Fr.bind
          (Fr.tryCatch (Fr.bind (hx b hb) (fun _ => Fr.pure _)) (loopHandler_fr _ _))
          (fun r => Fr.ite (hfe y vs b hy hb) (Fr.pure _)))

/-! Statements that finished normally, decomposed. -/

section okDecomp
variable {P : Program} {L : Lib} {n : Nat} {o : Nat → Nat} {s s' : St}

theorem exec_block_ok {ss : List Stmt} (h : runM (exec P L n (.block ss)) o s = (.ok (), s')) :
    ∃ m, n = m + 1 ∧ runM (execList P L m ss) o s = (.ok (), s') :=
  exec_block_inv h (by simp [Done])

theorem execList_cons_ok {x : Stmt} {xs : List Stmt} (h : runM (execList P L n (x :: xs)) o s = (.ok (), s')) :
    ∃ m s₁, n = m + 1 ∧ runM (exec P L m x) o s = (.ok (), s₁) ∧ runM (execList P L m xs) o s₁ = (.ok (), s') := by
  obtain ⟨m, rfl, hc⟩ := execList_cons_inv h (by simp [Done])
  rcases hc with ⟨e, -, hr⟩ | ⟨s₁, h1, h2⟩
  · cases hr
  · exact ⟨m, s₁, rfl, h1, h2⟩

theorem execList_nil_ok (h : runM (execList P L n []) o s = (.ok (), s')) : s' = s := by
  cases n with
  | zero => simp [execList, runM_throw] at h
  | succ m => rw [sym_listNil] at h; simp at h; exact h.symm

theorem exec_skip_ok (h : runM (exec P L n .skip) o s = (.ok (), s')) : s' = s := by
  cases n with
  | zero => simp [exec, runM_throw] at h
  | succ m => rw [sym_skip] at h; simp at h; exact h.symm

theorem exec_assign_var_ok {x : Nat} {e : Expr} (h : runM (exec P L n (.assign (.var x) e)) o s = (.ok (), s')) :
    ∃ m v s₁, runM (eval P L m e) o s = (.ok v, s₁) ∧
      s' = { s₁ with locals := (x, v) :: s₁.locals.filter (·.1 != x), uninit := s₁.uninit.erase x } := by
  cases n with
  | zero => simp [exec, runM_throw] at h
  | succ m =>
    rw [sym_assign] at h
    rcases he : runM (eval P L m e) o s with ⟨r, s₁⟩
    rw [he] at h
    rcases r with err | v
    · simp at h
    · cases m with
      | zero => simp [writePlace, runM_throw] at h
      | succ j => simp [sym_writeVar, sym_setLocal] at h; exact ⟨j + 1, v, s₁, he, h.symm⟩

theorem exec_mutate_var_ok {x : Nat} {f : String} {args : List Expr}
    (h : runM (exec P L n (.mutate (.var x) f args)) o s = (.ok (), s')) :
    ∃ m vs s₁ old new s₂, runM (evalList P L m args) o s = (.ok vs, s₁) ∧ s₁.locals.lookup x = some old ∧
      runM (L f (old :: vs)) o s₁ = (.ok new, s₂) ∧
      s' = { s₂ with locals := (x, new) :: s₂.locals.filter (·.1 != x), uninit := s₂.uninit.erase x } := by
  cases n with
  | zero => simp [exec, runM_throw] at h
  | succ m =>
    rw [sym_mutate] at h
    rcases he : runM (evalList P L m args) o s with ⟨r, s₁⟩
    rw [he] at h
    rcases r with err | vs
    · simp at h
    · cases m with
      | zero => simp [readPlace, runM_throw] at h
      | succ j =>
        simp only [andThen_ok, sym_readVar, sym_getLocal] at h
        split at h
        · simp at h
        · cases hl : s₁.locals.lookup x with
          | none => simp [hl] at h
          | some old =>
            simp only [hl, andThen_ok] at h
            rcases hf : runM (L f (old :: vs)) o s₁ with ⟨rf, s₂⟩
            rw [hf] at h
            rcases rf with err | new
            · simp at h
            · simp [sym_writeVar, sym_setLocal] at h
              exact ⟨j + 1, vs, s₁, old, new, s₂, he, hl, hf, h.symm⟩

theorem exec_ite_ok {c : Expr} {t e : Stmt} (h : runM (exec P L n (.ite c t e)) o s = (.ok (), s')) :
    ∃ m b s₁, runM (eval P L m c) o s = (.ok (.bool b), s₁) ∧
      runM (exec P L m (if b then t else e)) o s₁ = (.ok (), s') := by
  cases n with
  | zero => simp [exec, runM_throw] at h
  | succ m =>
    rw [sym_ite] at h
    rcases he : runM (eval P L m c) o s with ⟨r, s₁⟩
    rw [he] at h
    rcases r with err | v
    · simp at h
    · cases v <;> simp [asBool, runM_throw, andThen] at h
      rename_i b
      cases b <;> exact ⟨m, _, s₁, he, by simpa [runM_pure] using h⟩

theorem exec_forEach_ok {x : Nat} {e : Expr} {b : Stmt} (h : runM (exec P L n (.forEach x e b)) o s = (.ok (), s')) :
    ∃ m v s₁ xs s₂, runM (eval P L m e) o s = (.ok v, s₁) ∧ runM (elements m v) o s₁ = (.ok xs, s₂) ∧
      runM (forEachLoop P L m x xs b) o s₂ = (.ok (), s') := by
  cases n with
  | zero => simp [exec, runM_throw] at h
  | succ m =>
    rw [sym_forEach] at h
    rcases he : runM (eval P L m e) o s with ⟨r, s₁⟩
    rw [he] at h
    rcases r with err | v
    · simp at h
    · rcases hx : runM (elements m v) o s₁ with ⟨rx, s₂⟩
      simp only [andThen_ok] at h
      rw [hx] at h
      rcases rx with err | xs
      · simp at h
      · exact ⟨m, v, s₁, xs, s₂, he, hx, h⟩

end okDecomp

theorem fallOffEnd_not {P : Program} {L : Lib} {n : Nat} {o : Nat → Nat} {s s' : St} {r : Except Abrupt Unit}
    (h : runM (exec P L n .fallOffEnd) o s = (r, s')) : r ≠ .ok () ∧ ∀ w, r ≠ .error (.ret w) := by
  cases n with
  | zero => simp [exec, runM_throw] at h; rw [← h.1]; simp
  | succ m => rw [exec] at h; simp [runM_throw] at h; rw [← h.1]; simp

theorem execList_fallOffEnd_not {P : Program} {L : Lib} {n : Nat} {o : Nat → Nat} {s s' : St}
    {r : Except Abrupt Unit} (h : runM (execList P L n [.fallOffEnd]) o s = (r, s')) (hd : Done (r, s')) :
    r ≠ .ok () ∧ ∀ w, r ≠ .error (.ret w) := by
  obtain ⟨m, rfl, hc⟩ := execList_cons_inv h hd
  rcases hc with ⟨e, he, hr⟩ | ⟨s₁, h1, -⟩
  · obtain ⟨h1, h2⟩ := fallOffEnd_not he
    subst hr; exact ⟨by simp, fun w hw => h2 w (by rw [hw])⟩
  · exact absurd rfl (fallOffEnd_not h1).1

theorem eval_lit_ok {P : Program} {L : Lib} {k : Nat} {v w : Val} {o : Nat → Nat} {s s' : St}
    (h : runM (eval P L k (.lit v)) o s = (.ok w, s')) : w = v ∧ s' = s := by
  cases k with
  | zero => simp [eval, runM_throw] at h
  | succ j => rw [sym_lit] at h; simp at h; exact ⟨h.1.symm, h.2.symm⟩

theorem eval_lib_ok {P : Program} {L : Lib} {k : Nat} {f : String} {args : List Expr} {o : Nat → Nat}
    {s s' : St} {v : Val} (h : runM (eval P L k (.lib f args)) o s = (.ok v, s')) :
    ∃ j vs s₁, k = j + 1 ∧ runM (evalList P L j args) o s = (.ok vs, s₁) ∧ runM (L f vs) o s₁ = (.ok v, s') := by
  cases k with
  | zero => simp [eval, runM_throw] at h
  | succ j =>
    rw [sym_lib] at h
    rcases he : runM (evalList P L j args) o s with ⟨r, s₁⟩
    rw [he] at h
    rcases r with err | vs
    · simp at h
    · exact ⟨j, vs, s₁, rfl, he, h⟩

theorem evalList_nil_ok {P : Program} {L : Lib} {k : Nat} {o : Nat → Nat} {s s' : St} {vs : List Val}
    (h : runM (evalList P L k []) o s = (.ok vs, s')) : vs = [] ∧ s' = s := by
  cases k with
  | zero => simp [evalList, runM_throw] at h
  | succ j => rw [sym_nil] at h; simp at h; exact ⟨h.1, h.2.symm⟩

/-- A `decl` of a literal binds it. -/
theorem decl_lit {P : Program} {L : Lib} {k x : Nat} {v : Val} {o : Nat → Nat} {s s' : St}
    (h : runM (exec P L k (.decl x (.lit v))) o s = (.ok (), s')) :
    s' = { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x } := by
  obtain ⟨m, w, s₁, -, he, rfl⟩ := exec_decl_ok h
  obtain ⟨rfl, rfl⟩ := eval_lit_ok he
  rfl

theorem eval_var_ok {P : Program} {L : Lib} {k x : Nat} {o : Nat → Nat} {s s' : St} {v : Val}
    (h : runM (eval P L k (.var x)) o s = (.ok v, s')) : s.locals.lookup x = some v ∧ s' = s := by
  cases k with
  | zero => simp [eval, runM_throw] at h
  | succ j =>
    rw [sym_var, sym_getLocal] at h
    split at h
    · simp at h
    · cases hl : s.locals.lookup x <;> simp [hl] at h
      exact ⟨by rw [h.1], h.2.symm⟩

theorem evalList_var_ok {P : Program} {L : Lib} {k x : Nat} {o : Nat → Nat} {s s' : St} {vs : List Val}
    (h : runM (evalList P L k [.var x]) o s = (.ok vs, s')) : ∃ v, s.locals.lookup x = some v ∧ vs = [v] ∧ s' = s := by
  cases k with
  | zero => simp [evalList, runM_throw] at h
  | succ j =>
    rw [sym_cons] at h
    rcases he : runM (eval P L j (.var x)) o s with ⟨r, s₁⟩
    rw [he] at h
    rcases r with err | v
    · simp at h
    · obtain ⟨hl, rfl⟩ := eval_var_ok he
      simp only [andThen] at h
      obtain ⟨rfl, rfl⟩ := evalList_nil_ok' h
      exact ⟨v, hl, rfl, rfl⟩
where
  evalList_nil_ok' {k : Nat} {s s' : St} {r : List Val} {v : Val}
      (h : (andThen (runM (evalList P L k []) o s) fun vs s₂ => (Except.ok (v :: vs), s₂)) = (.ok r, s')) :
      r = [v] ∧ s' = s := by
    cases k with
    | zero => simp [evalList, runM_throw] at h
    | succ j => rw [sym_nil] at h; simp at h; exact ⟨h.1.symm, h.2.symm⟩

section evalDecomp
variable {P : Program} {L : Lib} {n : Nat} {o : Nat → Nat} {s s' : St}

theorem andThen_eq_ok {α β} {r : Except Abrupt α × St} {k : α → St → Except Abrupt β × St} {v : β} {t : St}
    (h : andThen r k = (.ok v, t)) : ∃ a s₁, r = (.ok a, s₁) ∧ k a s₁ = (.ok v, t) := by
  rcases r with ⟨e | a, s₁⟩
  · simp [andThen] at h
  · exact ⟨a, s₁, rfl, h⟩

theorem eval_field_var_ok {x i : Nat} {v : Val} {nm : String} {fs : List Val}
    (hx : s.locals.lookup x = some (.record nm fs))
    (h : runM (eval P L n (.field (.var x) i)) o s = (.ok v, s')) : fs[i]? = some v ∧ s' = s := by
  cases n with
  | zero => simp [eval, runM_throw] at h
  | succ j =>
    rw [sym_field] at h
    obtain ⟨w, s₁, h1, h2⟩ := andThen_eq_ok h
    obtain ⟨hw, rfl⟩ := eval_var_ok h1
    rw [hx] at hw; cases hw
    rw [sym_fieldOf] at h2
    cases hf : fs[i]? <;> simp [hf] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨rfl, rfl⟩

theorem eval_conv_lit_ok {kt k' : IntKind} {z : Int} {v : Val}
    (h : runM (eval P L n (.conv kt (.lit (.int k' z)))) o s = (.ok v, s')) :
    v = .int kt (convert kt z) ∧ s' = s := by
  cases n with
  | zero => simp [eval, runM_throw] at h
  | succ j =>
    rw [sym_conv] at h
    obtain ⟨w, s₁, h1, h2⟩ := andThen_eq_ok h
    obtain ⟨rfl, rfl⟩ := eval_lit_ok h1
    simp at h2
    exact ⟨h2.1.symm, h2.2.symm⟩

theorem eval_bin_ok {op : BinOp} {e₁ e₂ : Expr} {v : Val}
    (h : runM (eval P L n (.bin op e₁ e₂)) o s = (.ok v, s')) :
    ∃ j a b s₁ s₂, runM (eval P L j e₁) o s = (.ok a, s₁) ∧ runM (eval P L j e₂) o s₁ = (.ok b, s₂) ∧
      runM (evalBin op a b) o s₂ = (.ok v, s') := by
  cases n with
  | zero => simp [eval, runM_throw] at h
  | succ j =>
    rw [sym_bin] at h
    obtain ⟨a, s₁, h1, h2⟩ := andThen_eq_ok h
    obtain ⟨b, s₂, h3, h4⟩ := andThen_eq_ok h2
    exact ⟨j, a, b, s₁, s₂, h1, h3, h4⟩

theorem evalBin_add_i64 {x y : Int} {v : Val}
    (h : runM (evalBin .add (.int .i64 x) (.int .i64 y)) o s = (.ok v, s')) : v = .int .i64 (x + y) ∧ s' = s := by
  simp only [evalBin, asInt, runM_bind', runM_pure, andThen] at h
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ite_false, andThen, binop,
    checked, IntKind.signed] at h
  split at h
  next z hz =>
    simp [runM_pure] at h
    split at hz
    · simp at hz; rw [hz.2]; exact ⟨h.1.symm, h.2.symm⟩
    · rename_i hf; exact absurd trivial hf
  next => simp [runM_throw] at h

theorem evalList_cons_ok {e : Expr} {es : List Expr} {vs : List Val}
    (h : runM (evalList P L n (e :: es)) o s = (.ok vs, s')) :
    ∃ j v ws s₁, runM (eval P L j e) o s = (.ok v, s₁) ∧ runM (evalList P L j es) o s₁ = (.ok ws, s') ∧
      vs = v :: ws := by
  cases n with
  | zero => simp [evalList, runM_throw] at h
  | succ j =>
    rw [sym_cons] at h
    obtain ⟨v, s₁, h1, h2⟩ := andThen_eq_ok h
    obtain ⟨ws, s₂, h3, h4⟩ := andThen_eq_ok h2
    simp at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact ⟨j, v, ws, s₁, h1, h3, rfl⟩

theorem exec_decl_lookup {x : Nat} {e : Expr} (h : runM (exec P L n (.decl x e)) o s = (.ok (), s')) :
    ∃ j v s₁, runM (eval P L j e) o s = (.ok v, s₁) ∧ s'.locals.lookup x = some v := by
  obtain ⟨m, v, s₁, -, he, rfl⟩ := exec_decl_ok h
  exact ⟨m, v, s₁, he, by simp [List.lookup]⟩

theorem asBool_ok {v : Val} {b : Bool} (h : runM (asBool v) o s = (.ok b, s')) : v = .bool b ∧ s' = s := by
  cases v <;> simp [asBool, runM_pure, runM_throw] at h
  obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem eval_lnot_ok {e : Expr} {v : Val} (h : runM (eval P L n (.lnot e)) o s = (.ok v, s')) :
    ∃ j b, runM (eval P L j e) o s = (.ok (.bool b), s') ∧ v = .bool !b := by
  cases n with
  | zero => simp [eval, runM_throw] at h
  | succ j =>
    rw [sym_lnot] at h
    obtain ⟨a, s₁, h1, h2⟩ := andThen_eq_ok h
    obtain ⟨b, s₂, h3, h4⟩ := andThen_eq_ok h2
    obtain ⟨rfl, rfl⟩ := asBool_ok h3
    simp only [Prod.mk.injEq, Except.ok.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact ⟨j, b, h1, rfl⟩

theorem eval_lor_ok {e₁ e₂ : Expr} {v : Val} (h : runM (eval P L n (.lor e₁ e₂)) o s = (.ok v, s')) :
    ∃ j b₁ s₁, runM (eval P L j e₁) o s = (.ok (.bool b₁), s₁) ∧
      ((b₁ = true ∧ v = .bool true ∧ s' = s₁) ∨
        (b₁ = false ∧ ∃ b₂, runM (eval P L j e₂) o s₁ = (.ok (.bool b₂), s') ∧ v = .bool b₂)) := by
  cases n with
  | zero => simp [eval, runM_throw] at h
  | succ j =>
    rw [sym_lor] at h
    obtain ⟨a, s₁, h1, h2⟩ := andThen_eq_ok h
    obtain ⟨b, s₂, h3, h4⟩ := andThen_eq_ok h2
    obtain ⟨rfl, rfl⟩ := asBool_ok h3
    refine ⟨j, b, _, h1, ?_⟩
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h4
      obtain ⟨c, s₃, h5, h6⟩ := andThen_eq_ok h4
      obtain ⟨d, s₄, h7, h8⟩ := andThen_eq_ok h6
      obtain ⟨rfl, rfl⟩ := asBool_ok h7
      simp only [Prod.mk.injEq, Except.ok.injEq] at h8
      obtain ⟨rfl, rfl⟩ := h8
      exact Or.inr ⟨rfl, d, h5, rfl⟩
    · simp only [ite_true, Prod.mk.injEq, Except.ok.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact Or.inl ⟨rfl, rfl, rfl⟩

theorem eval_land_ok {e₁ e₂ : Expr} {v : Val} (h : runM (eval P L n (.land e₁ e₂)) o s = (.ok v, s')) :
    ∃ j b₁ s₁, runM (eval P L j e₁) o s = (.ok (.bool b₁), s₁) ∧
      ((b₁ = false ∧ v = .bool false ∧ s' = s₁) ∨
        (b₁ = true ∧ ∃ b₂, runM (eval P L j e₂) o s₁ = (.ok (.bool b₂), s') ∧ v = .bool b₂)) := by
  cases n with
  | zero => simp [eval, runM_throw] at h
  | succ j =>
    rw [sym_land] at h
    obtain ⟨a, s₁, h1, h2⟩ := andThen_eq_ok h
    obtain ⟨b, s₂, h3, h4⟩ := andThen_eq_ok h2
    obtain ⟨rfl, rfl⟩ := asBool_ok h3
    refine ⟨j, b, _, h1, ?_⟩
    cases b
    · simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq, Except.ok.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · simp only [ite_true] at h4
      obtain ⟨c, s₃, h5, h6⟩ := andThen_eq_ok h4
      obtain ⟨d, s₄, h7, h8⟩ := andThen_eq_ok h6
      obtain ⟨rfl, rfl⟩ := asBool_ok h7
      simp only [Prod.mk.injEq, Except.ok.injEq] at h8
      obtain ⟨rfl, rfl⟩ := h8
      exact Or.inr ⟨rfl, d, h5, rfl⟩

theorem eval_cmp_ok {op : CmpOp} {e₁ e₂ : Expr} {v : Val} (h : runM (eval P L n (.cmp op e₁ e₂)) o s = (.ok v, s')) :
    ∃ j a b s₁ s₂, runM (eval P L j e₁) o s = (.ok a, s₁) ∧ runM (eval P L j e₂) o s₁ = (.ok b, s₂) ∧
      runM (evalCmp op a b) o s₂ = (.ok v, s') := by
  cases n with
  | zero => simp [eval, runM_throw] at h
  | succ j =>
    rw [sym_cmp] at h
    obtain ⟨a, s₁, h1, h2⟩ := andThen_eq_ok h
    obtain ⟨b, s₂, h3, h4⟩ := andThen_eq_ok h2
    exact ⟨j, a, b, s₁, s₂, h1, h3, h4⟩

theorem evalCmp_int {op : CmpOp} {k : IntKind} {a b : Int} {v : Val}
    (h : runM (evalCmp op (.int k a) (.int k b)) o s = (.ok v, s')) :
    v = .bool (match op with
      | .lt => decide (a < b) | .le => decide (a ≤ b) | .gt => decide (b < a) | .ge => decide (b ≤ a)
      | .eq => decide (a = b) | .ne => !decide (a = b)) ∧ s' = s := by
  simp only [evalCmp, Val.cmp, ite_true, runM_pure, Prod.mk.injEq, Except.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, rfl⟩
  have hc : compare a b = if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt := by
    simp only [compare, compareOfLessAndEq]
  cases op <;> simp only [hc, cmp_eq_lt, cmp_ne_gt, cmp_eq_gt, cmp_ne_lt, cmp_eq_eq]
  simp only [bne, cmp_eq_eq]

theorem eval_lib1_ok {f : String} {e : Expr} {v : Val} (h : runM (eval P L n (.lib f [e])) o s = (.ok v, s')) :
    ∃ j w s₁, runM (eval P L j e) o s = (.ok w, s₁) ∧ runM (L f [w]) o s₁ = (.ok v, s') := by
  obtain ⟨j, vs, s₁, -, hl, hc⟩ := eval_lib_ok h
  obtain ⟨j1, w, ws, t1, hw, hnil, rfl⟩ := evalList_cons_ok hl
  obtain ⟨rfl, rfl⟩ := evalList_nil_ok hnil
  exact ⟨j1, w, s₁, hw, hc⟩

theorem eval_field_ok {e : Expr} {i : Nat} {v : Val} (h : runM (eval P L n (.field e i)) o s = (.ok v, s')) :
    ∃ j nm fs, runM (eval P L j e) o s = (.ok (.record nm fs), s') ∧ fs[i]? = some v := by
  cases n with
  | zero => simp [eval, runM_throw] at h
  | succ j =>
    rw [sym_field] at h
    obtain ⟨w, s₁, h1, h2⟩ := andThen_eq_ok h
    cases w
    case record nm fs =>
      rw [sym_fieldOf] at h2
      cases hf : fs[i]? <;> simp [hf] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨j, nm, fs, h1, hf⟩
    all_goals simp [fieldOf, runM_throw] at h2

theorem exec_eval_ok {e : Expr} (h : runM (exec P L n (.eval e)) o s = (.ok (), s')) :
    ∃ j v, runM (eval P L j e) o s = (.ok v, s') := by
  cases n with
  | zero => simp [exec, runM_throw] at h
  | succ j =>
    rw [sym_evalStmt] at h
    obtain ⟨v, s₁, h1, h2⟩ := andThen_eq_ok h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨-, rfl⟩ := h2
    exact ⟨j, v, h1⟩

theorem exec_ite_normal {c : Expr} {t e : Stmt} {r : Except Abrupt Unit} (hc : ∀ m, NB (eval P L m c))
    (h : runM (exec P L n (.ite c t e)) o s = (r, s')) (hr : Normal r) :
    ∃ m b s₁, runM (eval P L m c) o s = (.ok (.bool b), s₁) ∧
      runM (exec P L m (if b then t else e)) o s₁ = (r, s') := by
  cases n with
  | zero => simp [exec, runM_throw] at h; rcases hr with h' | h' | h' <;> rw [← h.1] at h' <;> cases h'
  | succ m =>
    rw [sym_ite] at h
    rcases he : runM (eval P L m c) o s with ⟨rc, s₁⟩
    rw [he] at h
    rcases rc with err | v
    · simp only [andThen, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := hc m o s; rw [he] at this
      rcases hr with h' | h' | h' <;> cases h'
      · exact absurd rfl this.1
      · exact absurd rfl this.2
    · cases v <;> simp only [andThen, asBool, runM_throw, runM_pure, Prod.mk.injEq] at h
      all_goals try (obtain ⟨rfl, rfl⟩ := h; rcases hr with h' | h' | h' <;> cases h')
      rename_i b
      exact ⟨m, b, s₁, he, by cases b <;> simpa using h⟩

theorem exec_skip_any {r : Except Abrupt Unit} (h : runM (exec P L n .skip) o s = (r, s')) : s' = s := by
  cases n with
  | zero => simp [exec, runM_throw] at h; exact h.2.symm
  | succ m => rw [sym_skip] at h; simp at h; exact h.2.symm

theorem exec_brk_any {r : Except Abrupt Unit} (h : runM (exec P L n .brk) o s = (r, s')) : s' = s := by
  cases n with
  | zero => simp [exec, runM_throw] at h; exact h.2.symm
  | succ m => simp [exec, runM_throw] at h; exact h.2.symm

theorem execList_nil_any {r : Except Abrupt Unit} (h : runM (execList P L n []) o s = (r, s')) : s' = s := by
  cases n with
  | zero => simp [execList, runM_throw] at h; exact h.2.symm
  | succ m => rw [sym_listNil] at h; simp at h; exact h.2.symm

theorem Normal.done {r : Except Abrupt Unit} {s : St} (h : Normal r) : Done (r, s) := by
  rcases h with rfl | rfl | rfl <;> simp [Done]

end evalDecomp


/-- A range-`for` over (a sublist of) `vs₀` whose iterations keep `Inv` when they
end normally and meet `Q` when they `return`: the loop keeps `Inv` or returns a
value meeting `Q`. -/
theorem forEachLoop_ret {P : Program} {L : Lib} {x : Nat} {b : Stmt} {o : Nat → Nat}
    (Inv : St → Prop) (Q : Val → Prop) (vs₀ : List Val)
    (hbody : ∀ n v s r s', v ∈ vs₀ → Inv s →
      runM (exec P L n b) o { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }
        = (r, s') → (Normal r → Inv s') ∧ ∀ w, r = .error (.ret w) → Q w) :
    ∀ n vs s r s', (∀ v ∈ vs, v ∈ vs₀) → Inv s → runM (forEachLoop P L n x vs b) o s = (r, s') →
      (r = .ok () → Inv s') ∧ ∀ w, r = .error (.ret w) → Q w := by
  intro n
  induction n with
  | zero => intro vs s r s' _ _ h; simp [forEachLoop, runM_throw] at h; rw [← h.1]; simp
  | succ n ih =>
    intro vs s r s' hsub hs h
    cases vs with
    | nil =>
      simp [forEachLoop, runM_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ => hs, by simp⟩
    | cons v vs =>
      have hv : v ∈ vs₀ := hsub v (by simp)
      have hsub' : ∀ w ∈ vs, w ∈ vs₀ := fun w hw => hsub w (by simp [hw])
      simp only [forEachLoop, runM_bind, runM_setLocal, runM_tryCatch] at h
      rcases hr : runM (exec P L n b) o
          { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x } with ⟨r₁, s₁⟩
      rw [hr] at h
      obtain ⟨hN, hQ⟩ := hbody n v s r₁ s₁ hv hs hr
      rcases r₁ with a | u
      · cases a <;> simp [runM_pure, runM_throw] at h
        · obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ => hN (Or.inr (Or.inl rfl)), by simp⟩
        · exact ih vs s₁ r s' hsub' (hN (Or.inr (Or.inr rfl))) h
        all_goals (obtain ⟨rfl, rfl⟩ := h; refine ⟨by simp, ?_⟩)
        all_goals (intro w hw; cases hw <;> exact hQ _ rfl)
      · simp [runM_pure] at h
        exact ih vs s₁ r s' hsub' (hN (Or.inl rfl)) h

/-- A range-`for` over a list, indexed by the elements left, whose body may
`break`: iterations that end normally or `continue` keep `Inv`, a `break` leaves
`Brk`. The loop ends with `Inv []` or `Brk`. -/
theorem forEachLoop_list_brk {P : Program} {L : Lib} {x : Nat} {b : Stmt} {o : Nat → Nat}
    (Inv : List Val → St → Prop) (Brk : St → Prop)
    (hbody : ∀ n v vs s r s', Inv (v :: vs) s →
      runM (exec P L n b) o { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x }
        = (r, s') → (r = .ok () ∨ r = .error .cont → Inv vs s') ∧ (r = .error .brk → Brk s')) :
    ∀ n vs s s', Inv vs s → runM (forEachLoop P L n x vs b) o s = (.ok (), s') → Inv [] s' ∨ Brk s' := by
  intro n
  induction n with
  | zero => intro vs s s' _ h; simp [forEachLoop, runM_throw] at h
  | succ n ih =>
    intro vs s s' hs h
    cases vs with
    | nil => simp [forEachLoop, runM_pure] at h; rw [← h]; exact Or.inl hs
    | cons v vs =>
      simp only [forEachLoop, runM_bind, runM_setLocal, runM_tryCatch] at h
      rcases hr : runM (exec P L n b) o
          { s with locals := (x, v) :: s.locals.filter (·.1 != x), uninit := s.uninit.erase x } with ⟨r₁, s₁⟩
      rw [hr] at h
      obtain ⟨hN, hB⟩ := hbody n v vs s r₁ s₁ hs hr
      rcases r₁ with a | u
      · cases a <;> simp [runM_pure, runM_throw] at h
        · rw [← h]; exact Or.inr (hB rfl)
        · exact ih vs s₁ s' (hN (Or.inr rfl)) h
      · simp [runM_pure] at h
        exact ih vs s₁ s' (hN (Or.inl rfl)) h

/-! `uninit` stays empty: statements without `declUninit` keep an empty `uninit`
empty in every outcome a loop absorbs. -/

def Ue {α} (m : M α) : Prop :=
  ∀ o s r s', runM m o s = (r, s') → Soft r → s.uninit = [] → s'.uninit = []

theorem Ue.of {α} {m : M α} (hk : KL m) (hn : NB m) : Ue m := by
  intro o s r s' h hs hu
  rcases r with e | v
  · have := hn o s; rw [h] at this; cases e <;> simp_all [Soft]
  · rw [(hk o s v s' h).2, hu]

theorem Ue.pure {α} (a : α) : Ue (pure a : M α) := Ue.of (KL.pure a) (NB.pure a)

theorem Ue.throw {α} (e : Abrupt) : Ue (throw e : M α) := by
  intro o s r s' h _ hu; simp [runM_throw] at h; rw [← h.2, hu]

theorem Ue.bind {α β} {m : M α} {f : α → M β} (hm : Ue m) (hf : ∀ a, Ue (f a)) : Ue (m >>= f) := by
  intro o s r s' h hs hu
  rw [runM_bind'] at h
  rcases hr : runM m o s with ⟨r1, s1⟩
  rw [hr] at h
  rcases r1 with e | a
  · simp only [andThen, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact hm o s _ _ hr (by cases e <;> simp_all [Soft]) hu
  · simp only [andThen] at h; exact hf a o s1 r s' h hs (hm o s _ s1 hr trivial hu)

theorem Ue.ite {α} {c : Prop} [Decidable c] {a b : M α} (ha : Ue a) (hb : Ue b) : Ue (if c then a else b) := by
  split <;> assumption

theorem ue_tryCatch_loop {α : Type} {m : M α} (a b : α) (hm : Ue m) :
    Ue (MonadExcept.tryCatch m
      (fun e => match e with | Abrupt.brk => (pure a : M α) | Abrupt.cont => pure b | e => throw e)) := by
  intro o s r s' h hs hu
  rw [runM_tryCatch] at h
  rcases hm' : runM m o s with ⟨r1, s1⟩
  rw [hm'] at h
  rcases r1 with e | v
  · cases e <;> simp [runM_pure, runM_throw, runM_bind, runM_modify] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      first | exact hm o s _ _ hm' trivial hu | simp_all [Soft]
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hm o s _ _ hm' trivial hu

theorem ue_setLocal (x : Nat) (v : Val) : Ue (setLocal x v) := by
  intro o s r s' h _ hu; rw [runM_setLocal] at h; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp [hu]

mutual
/-- Library keys satisfy `k`, and no `declUninit`. -/
def stmtU (k : String → Bool) : Cxx.Stmt → Bool
  | .skip | .brk | .cont | .fallOffEnd | .ret none => true
  | .declUninit _ => false
  | .decl _ e | .ret (some e) | .eval e | .check e => exprK k e
  | .assign p e => placeK k p && exprK k e
  | .mutate p f args => placeK k p && k f && exprListK k args
  | .block ss => stmtListU k ss
  | .ite c t e => exprK k c && stmtU k t && stmtU k e
  | .loop c b st => exprK k c && stmtU k b && stmtU k st
  | .doWhile b c => stmtU k b && exprK k c
  | .forEach _ e b => exprK k e && stmtU k b
  -- `Ue` constrains normal ends only, and a handler runs after an exception.
  | .tryAll _ _ => false
  | .tryStd _ _ _ _ => false
  | .scope _ _ => false
def stmtListU (k : String → Bool) : List Cxx.Stmt → Bool
  | [] => true
  | st :: ss => stmtU k st && stmtListU k ss
end

theorem uninitEmpty (P : Program) (L : Lib) (k : String → Bool) (hK : ∀ f, k f = true → ∀ args, KL (L f args))
    (hN : ∀ f, k f = true → ∀ args, NB (L f args)) : ∀ n,
    (∀ p v, placeK k p = true → Ue (writePlace P L n p v)) ∧
    (∀ st, stmtU k st = true → Ue (exec P L n st)) ∧
    (∀ ss, stmtListU k ss = true → Ue (execList P L n ss)) ∧
    (∀ y vs b, stmtU k b = true → Ue (forEachLoop P L n y vs b)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros
    · simp only [writePlace]; exact Ue.throw _
    · simp only [exec]; exact Ue.throw _
    · simp only [execList]; exact Ue.throw _
    · simp only [forEachLoop]; exact Ue.throw _
  | succ n ih =>
    obtain ⟨hw, hx, hxs, hfe⟩ := ih
    have he : ∀ e, exprK k e = true → Ue (eval P L n e) := fun e h =>
      Ue.of ((evalKL P L k hK n).1 e h) ((noBC P L k hN n).1 e h)
    have hes : ∀ es, exprListK k es = true → Ue (evalList P L n es) := fun es h =>
      Ue.of ((evalKL P L k hK n).2 es h) ((noBC P L k hN n).2.1 es h)
    have hr : ∀ p, placeK k p = true → Ue (readPlace P L n p) := fun p h =>
      Ue.of (kl_readPlace P L k hK n p h) ((noBC P L k hN n).2.2.1 p h)
    have hlib : ∀ f, k f = true → ∀ args, Ue (L f args) := fun f h args => Ue.of (hK f h args) (hN f h args)
    have hb : ∀ v, Ue (asBool v) := fun v => Ue.of (kl_asBool v) (nb_asBool v)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p v hp
      cases p with
      | var y => simp only [writePlace]; exact ue_setLocal y v
      | field p i =>
        simp only [placeK] at hp; simp only [writePlace]
        refine Ue.bind (hr p hp) (fun r => Ue.bind (Ue.of (kl_fieldOf r i) (nb_fieldOf r i)) (fun fv => ?_))
        repeat' (first
          | exact Ue.pure _
          | exact Ue.throw _
          | exact Ue.of (kl_setField _ _ _) (nb_setField _ _ _)
          | (apply hw <;> assumption)
          | refine Ue.bind ?_ (fun _ => ?_)
          | refine Ue.ite ?_ ?_
          | split)
      | index p i =>
        simp only [placeK, Bool.and_eq_true] at hp; simp only [writePlace]
        exact Ue.bind (he i hp.2) (fun _ => Ue.bind (hr p hp.1) (fun _ =>
          Ue.bind (Ue.of (kl_setElem _ _ _) (nb_setElem _ _ _)) (fun _ => hw p _ hp.1)))
    · intro st h
      cases st
      case loop c b st =>
        have hloop := h
        simp only [stmtU, Bool.and_eq_true] at h
        obtain ⟨⟨hc, hb'⟩, hst⟩ := h
        rw [exec]
        exact Ue.bind (he c hc) (fun v => Ue.bind (hb v) (fun bb => Ue.ite
          (Ue.bind (ue_tryCatch_loop _ _ (Ue.bind (hx b hb') (fun _ => Ue.pure _)))
            (fun r => Ue.ite (Ue.bind (hx st hst) (fun _ => hx _ hloop)) (Ue.pure _))) (Ue.pure _)))
      case doWhile b c =>
        have hloop := h
        simp only [stmtU, Bool.and_eq_true] at h
        obtain ⟨hb', hc⟩ := h
        rw [exec]
        exact Ue.bind (ue_tryCatch_loop _ _ (Ue.bind (hx b hb') (fun _ => Ue.pure _)))
          (fun r => Ue.ite (Ue.bind (he c hc) (fun v => Ue.bind (hb v)
            (fun bb => Ue.ite (hx _ hloop) (Ue.pure _)))) (Ue.pure _))
      case forEach y e b =>
        simp only [stmtU, Bool.and_eq_true] at h
        rw [exec]
        exact Ue.bind (he e h.1) (fun v => Ue.bind (Ue.of (kl_elements n v) (nb_elements n v))
          (fun xs => hfe y xs b h.2))
      case decl y e =>
        simp only [stmtU] at h
        rw [exec]; exact Ue.bind (he e h) (fun v => ue_setLocal y v)
      case declUninit y => simp [stmtU] at h
      case assign p e =>
        simp only [stmtU, Bool.and_eq_true] at h
        rw [exec]; exact Ue.bind (he e h.2) (fun v => hw p v h.1)
      case mutate p f args =>
        simp only [stmtU, Bool.and_eq_true] at h
        obtain ⟨⟨hp, hf⟩, ha⟩ := h
        rw [exec]
        exact Ue.bind (hes args ha) (fun vs => Ue.bind (hr p hp) (fun old =>
          Ue.bind (hlib f hf _) (fun nv => hw p nv hp)))
      case block ss =>
        simp only [stmtU] at h; rw [exec]; exact hxs ss h
      case ite c t e =>
        simp only [stmtU, Bool.and_eq_true] at h
        obtain ⟨⟨hc, ht⟩, hel⟩ := h
        rw [exec]
        exact Ue.bind (he c hc) (fun v => Ue.bind (hb v) (fun bb => Ue.ite (hx t ht) (hx e hel)))
      case ret oe =>
        cases oe with
        | none => rw [exec]; exact Ue.throw _
        | some e => simp only [stmtU] at h; rw [exec]; exact Ue.bind (he e h) (fun _ => Ue.throw _)
      case eval e => simp only [stmtU] at h; rw [exec]; exact Ue.bind (he e h) (fun _ => Ue.pure _)
      case check c =>
        simp only [stmtU] at h; rw [exec]
        exact Ue.bind (he c h) (fun v => Ue.bind (hb v) (fun bb =>
          Ue.ite (Ue.bind (Ue.of (kl_choose 2) (nb_choose 2)) (fun _ => Ue.ite (Ue.throw _) (Ue.pure _))) (Ue.pure _)))
      case tryAll => simp [stmtU] at h
      case tryStd => simp [stmtU] at h
      case scope => simp [stmtU] at h
      all_goals (rw [exec]; first | exact Ue.pure _ | exact Ue.throw _)
    · intro ss h
      cases ss with
      | nil => rw [execList]; exact Ue.pure _
      | cons st ss =>
        simp only [stmtListU, Bool.and_eq_true] at h
        rw [execList]; exact Ue.bind (hx st h.1) (fun _ => hxs ss h.2)
    · intro y vs b hb'
      cases vs with
      | nil => rw [forEachLoop]; exact Ue.pure _
      | cons v vs =>
        rw [forEachLoop]
        exact Ue.bind (ue_setLocal y v) (fun _ => Ue.bind
          (ue_tryCatch_loop _ _ (Ue.bind (hx b hb') (fun _ => Ue.pure _)))
          (fun r => Ue.ite (hfe y vs b hb') (Ue.pure _)))

theorem sym_brk {P : Program} {L : Lib} {n : Nat} {o : Nat → Nat} {s : St} :
    runM (exec P L (n + 1) .brk) o s = (.error .brk, s) := by
  simp only [exec]; rfl

theorem exec_ite_gen {P : Program} {L : Lib} {n : Nat} {o : Nat → Nat} {s s' : St} {c : Expr} {t e : Stmt}
    {r : Except Abrupt Unit} (h : runM (exec P L n (.ite c t e)) o s = (r, s')) (hd : Done (r, s')) :
    (∃ m b s₁, runM (eval P L m c) o s = (.ok (.bool b), s₁) ∧
      runM (exec P L m (if b then t else e)) o s₁ = (r, s')) ∨
    (∃ m err s₁, runM (eval P L m c) o s = (.error err, s₁) ∧ r = .error err) ∨
    (∃ msg, r = .error (.stuck msg)) := by
  cases n with
  | zero => simp [exec, runM_throw] at h; rw [← h.1] at hd; exact absurd rfl hd
  | succ m =>
    rw [sym_ite] at h
    rcases he : runM (eval P L m c) o s with ⟨rc, s₁⟩
    rw [he] at h
    rcases rc with err | v
    · simp only [andThen, Prod.mk.injEq] at h
      exact Or.inr (Or.inl ⟨m, err, s₁, he, h.1.symm⟩)
    · cases v <;> simp only [andThen, asBool, runM_throw, runM_pure, Prod.mk.injEq] at h
      all_goals try (exact Or.inr (Or.inr ⟨_, h.1.symm⟩))
      rename_i b
      exact Or.inl ⟨m, b, s₁, he, by cases b <;> simpa using h⟩

/-- `{ return e; }` with `e` evaluating to `w` returns `w`. -/
theorem block_ret {P : Program} {L : Lib} {n : Nat} {o : Nat → Nat} {s s' : St} {e : Expr}
    {r : Except Abrupt Unit} (h : runM (exec P L n (.block [.ret (some e)])) o s = (r, s')) (hd : Done (r, s')) :
    ∃ m, (∃ w s₁, runM (eval P L m e) o s = (.ok w, s₁) ∧ r = .error (.ret w)) ∨
      (∃ err s₁, runM (eval P L m e) o s = (.error err, s₁) ∧ r = .error err) := by
  obtain ⟨m, -, h⟩ := exec_block_inv h hd
  obtain ⟨m1, -, hc⟩ := execList_cons_inv h hd
  rcases hc with ⟨err, he, rfl⟩ | ⟨s₁, h1, -⟩
  · cases m1 with
    | zero => simp [exec, runM_throw] at he; rw [← he.1] at hd; exact absurd rfl hd
    | succ k =>
      rw [sym_retSome] at he
      rcases hv : runM (eval P L k e) o s with ⟨rv, s₁⟩
      rw [hv] at he
      rcases rv with err' | w
      · simp only [andThen, Prod.mk.injEq, Except.error.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact ⟨k, Or.inr ⟨err', s₁, hv, rfl⟩⟩
      · simp only [andThen, Prod.mk.injEq, Except.error.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact ⟨k, Or.inl ⟨w, s₁, hv, rfl⟩⟩
  · cases m1 with
    | zero => simp [exec, runM_throw] at h1
    | succ k =>
      rw [sym_retSome] at h1
      rcases hv : runM (eval P L k e) o s with ⟨rv, _⟩
      rw [hv] at h1
      rcases rv <;> simp [andThen] at h1


/-- Neither a normal end nor a `return`: runs the property does not speak about. -/
def Bad (r : Except Abrupt Unit) : Prop := ¬ Normal r ∧ ∀ w, r ≠ .error (.ret w)

theorem eval_lit_err {P : Program} {L : Lib} {k : Nat} {v : Val} {o : Nat → Nat} {s s' : St} {err : Abrupt}
    (h : runM (eval P L k (.lit v)) o s = (.error err, s')) : err = .outOfFuel := by
  cases k with
  | zero => simp [eval, runM_throw] at h; exact h.1.symm
  | succ j => rw [sym_lit] at h; simp at h

theorem exec_skip_res {P : Program} {L : Lib} {n : Nat} {o : Nat → Nat} {s s' : St} {r : Except Abrupt Unit}
    (h : runM (exec P L n .skip) o s = (r, s')) (hd : Done (r, s')) : r = .ok () ∧ s' = s := by
  cases n with
  | zero => simp [exec, runM_throw] at h; rw [← h.1] at hd; exact absurd rfl hd
  | succ m => rw [sym_skip] at h; simp at h; exact ⟨h.1.symm, h.2.symm⟩


theorem eval_mkOpt_var_ok {P : Program} {L : Lib} {k x : Nat} {t : Ty} {o : Nat → Nat} {s s' : St} {w v : Val}
    (hx : s.locals.lookup x = some v) (h : runM (eval P L k (.mkOpt t (.var x))) o s = (.ok w, s')) :
    w = .opt t (some v) ∧ s' = s := by
  cases k with
  | zero => simp [eval, runM_throw] at h
  | succ j =>
    rw [sym_mkOpt] at h
    obtain ⟨a, s₁, h1, h2⟩ := andThen_eq_ok h
    obtain ⟨ha, rfl⟩ := eval_var_ok h1
    rw [hx] at ha; cases ha
    simp only [Prod.mk.injEq, Except.ok.injEq] at h2
    exact ⟨h2.1.symm, h2.2.symm⟩


theorem bad_concl {X : Prop} {Y : Val → Prop} {r : Except Abrupt Unit} (h : Bad r) :
    (Normal r → X) ∧ ∀ w, r = .error (.ret w) → Y w :=
  ⟨fun hn => absurd hn h.1, fun w hw => absurd hw (h.2 w)⟩

theorem execList_nil_res {P : Program} {L : Lib} {n : Nat} {o : Nat → Nat} {s s' : St} {r : Except Abrupt Unit}
    (h : runM (execList P L n []) o s = (r, s')) (hd : Done (r, s')) : r = .ok () ∧ s' = s := by
  cases n with
  | zero => simp [execList, runM_throw] at h; rw [← h.1] at hd; exact absurd rfl hd
  | succ m => rw [sym_listNil] at h; simp at h; exact ⟨h.1.symm, h.2.symm⟩

theorem ok_or_bad_concl {X : Prop} {Y : Val → Prop} {e : Abrupt}
    (h : (Except.error e : Except Abrupt Unit) = .ok () ∨ (¬ Normal (.error e) ∧ ∀ w, (Except.error e : Except Abrupt Unit) ≠ .error (.ret w))) :
    (Normal (.error e) → X) ∧ ∀ w, (Except.error e : Except Abrupt Unit) = .error (.ret w) → Y w := by
  rcases h with h | h
  · cases h
  · exact bad_concl h

theorem exec_forEach_gen {P : Program} {L : Lib} {n : Nat} {o : Nat → Nat} {s s' : St} {x : Nat} {e : Expr}
    {b : Stmt} {r : Except Abrupt Unit} (h : runM (exec P L n (.forEach x e b)) o s = (r, s')) (hd : Done (r, s')) :
    (∃ m v s₁ xs s₂, runM (eval P L m e) o s = (.ok v, s₁) ∧ runM (elements m v) o s₁ = (.ok xs, s₂) ∧
      runM (forEachLoop P L m x xs b) o s₂ = (r, s')) ∨
    (∃ m err s₁, runM (eval P L m e) o s = (.error err, s₁) ∧ r = .error err) ∨
    (∃ m v s₁ err s₂, runM (eval P L m e) o s = (.ok v, s₁) ∧ runM (elements m v) o s₁ = (.error err, s₂) ∧
      r = .error err) := by
  cases n with
  | zero => simp [exec, runM_throw] at h; rw [← h.1] at hd; exact absurd rfl hd
  | succ m =>
    rw [sym_forEach] at h
    rcases he : runM (eval P L m e) o s with ⟨re, s₁⟩
    rw [he] at h
    rcases re with err | v
    · simp only [andThen, Prod.mk.injEq] at h
      exact Or.inr (Or.inl ⟨m, err, s₁, he, h.1.symm⟩)
    · simp only [andThen_ok] at h
      rcases hx : runM (elements m v) o s₁ with ⟨rx, s₂⟩
      rw [hx] at h
      rcases rx with err | xs
      · simp only [andThen, Prod.mk.injEq] at h
        exact Or.inr (Or.inr ⟨m, v, s₁, err, s₂, he, hx, h.1.symm⟩)
      · exact Or.inl ⟨m, v, s₁, xs, s₂, he, hx, h⟩

theorem exec_ret_gen {P : Program} {L : Lib} {n : Nat} {o : Nat → Nat} {s s' : St} {e : Expr}
    {r : Except Abrupt Unit} (h : runM (exec P L n (.ret (some e))) o s = (r, s')) (hd : Done (r, s')) :
    ∃ m, (∃ w s₁, runM (eval P L m e) o s = (.ok w, s₁) ∧ r = .error (.ret w)) ∨
      (∃ err s₁, runM (eval P L m e) o s = (.error err, s₁) ∧ r = .error err) := by
  cases n with
  | zero => simp [exec, runM_throw] at h; rw [← h.1] at hd; exact absurd rfl hd
  | succ k =>
    rw [sym_retSome] at h
    rcases hv : runM (eval P L k e) o s with ⟨rv, s₁⟩
    rw [hv] at h
    rcases rv with err | w
    · simp only [andThen, Prod.mk.injEq] at h
      exact ⟨k, Or.inr ⟨err, s₁, hv, h.1.symm⟩⟩
    · simp only [andThen, Prod.mk.injEq] at h
      exact ⟨k, Or.inl ⟨w, s₁, hv, h.1.symm⟩⟩

theorem elements_bad {n : Nat} {v : Val} {o : Nat → Nat} {s s' : St} {err : Abrupt}
    (h : runM (elements n v) o s = (.error err, s')) : Bad (.error err) := by
  have hnr := nr_elements n v o s
  have hnb := nb_elements n v o s
  rw [h] at hnr hnb
  simp only at hnr hnb
  refine ⟨fun hn => ?_, fun w hw => hnr w (by rw [Except.error.inj hw])⟩
  rcases hn with h' | h' | h'
  · cases h'
  · exact hnb.1 (by rw [Except.error.inj h'])
  · exact hnb.2 (by rw [Except.error.inj h'])

end Proofs
