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

/-
  The fast interpreter: the reference interpreter's algorithm on a concrete
  machine state, proved to agree with it (`frun_toRes`), hence with
  `BigStep` (`frun_sound`, `frun_complete`).

  Untrusted: everything here is proved against `LHL/Core.lean`.

  Machine state (`MState`):

  * global scalars: `Std.HashMap GVar Int`, absent names read `0`;
  * global arrays: `Std.HashMap GAVar (Array Int)`, absent names are empty;
    a store runs `HashMap.modify` with `Array.setIfInBounds`, which updates
    the array in place when the state is used linearly (the interpreter
    never keeps an old state alive, and a call hands its globals to the
    callee before running it, see `frun`'s `call` case);
  * locals: `Std.HashMap Var Int`, absent names read `0`.

  The abstraction `MState.toState` reads every map with its default, so a
  machine state stands for the Core state that is `0`/empty outside its
  finite support.  The theorem is exact, not up to observation:
  `(frun n F c m hs).map MRes.toRes = run n F c m.toState hs`.
-/
import LHL.Interp.Complete
import Std.Data.HashMap

namespace LHL

instance : Hashable Var := ⟨fun x => hash x.name⟩
instance : Hashable GVar := ⟨fun x => hash x.name⟩
instance : Hashable GAVar := ⟨fun x => hash x.name⟩
instance : Hashable PName := ⟨fun x => hash x.name⟩

namespace Interp

/-! ## Machine states and their abstraction -/

/-- Concrete global state. -/
structure MGlob where
  vars : Std.HashMap GVar Int
  arrs : Std.HashMap GAVar (Array Int)

/-- Concrete state: globals and the running procedure's locals. -/
structure MState where
  glob : MGlob
  loc : Std.HashMap Var Int

def MGlob.toGlob (g : MGlob) : GlobalState where
  vars := fun x => g.vars.getD x 0
  arrs := fun a => (g.arrs.getD a #[]).toList

def MState.toState (m : MState) : State where
  glob := m.glob.toGlob
  loc := fun x => m.loc.getD x 0

/-- A concrete exit. -/
inductive MExit where
  | ok (m : MState)
  | ret (mv : Option Int) (m : MState)

def MExit.state : MExit → MState
  | .ok m => m
  | .ret _ m => m

def MExit.toExit : MExit → Exit
  | .ok m => .ok m.toState
  | .ret mv m => .ret mv m.toState

/-- The result of a fast run. -/
abbrev MRes := Outcome (Except Fault MExit × List Int)

def MRes.toRes : Except Fault MExit × List Int → Except Fault Exit × List Int
  | (.ok e, hs) => (.ok e.toExit, hs)
  | (.error k, hs) => (.error k, hs)

/-! ## State operations -/

@[inline] def MState.updLocal (m : MState) (x : Var) (v : Int) : MState :=
  { m with loc := m.loc.insert x v }

@[inline] def MState.updGVar (m : MState) (gx : GVar) (v : Int) : MState :=
  { m with glob := { m.glob with vars := m.glob.vars.insert gx v } }

/-- In place when `m` is not shared. -/
@[inline] def MState.store (m : MState) (ga : GAVar) (i : Nat) (v : Int) : MState :=
  { m with glob := { m.glob with arrs := m.glob.arrs.modify ga (·.setIfInBounds i v) } }

@[inline] def MState.arr (m : MState) (ga : GAVar) : Array Int :=
  m.glob.arrs.getD ga #[]

/-- Parameters bound to values, as `assignParams`. -/
def fassignParams : List Var → List Int → Std.HashMap Var Int
  | [], _ => ∅
  | _, [] => ∅
  | x :: xs, v :: vs => (fassignParams xs vs).insert x v

/-! ## Expression evaluation -/

def fevalExpr : Expr → MState → Except Fault Int
  | .lit n, _ => .ok n
  | .lvar x, m => .ok (m.loc.getD x 0)
  | .gvar gx, m => .ok (m.glob.vars.getD gx 0)
  | .aread ga idx, m =>
      match fevalExpr idx m with
      | .error k => .error k
      | .ok i =>
          if 0 ≤ i then
            match (m.arr ga)[i.toNat]? with
            | some v => .ok v
            | none => .error .readOutOfBounds
          else .error .readOutOfBounds
  | .intBinop op e₁ e₂, m =>
      match fevalExpr e₁ m with
      | .error k => .error k
      | .ok v₁ =>
          match fevalExpr e₂ m with
          | .error k => .error k
          | .ok v₂ => op.apply v₁ v₂
  | .intUnop op e, m =>
      match fevalExpr e m with
      | .error k => .error k
      | .ok v => .ok (op.apply v)
  | .bvLit w n, _ => .ok (BV.val (BV.ofVal w n))
  | .bvCast w e, m =>
      match fevalExpr e m with
      | .error k => .error k
      | .ok v => .ok (BV.val (BV.ofVal w v))
  | .bvSCast w e, m =>
      match fevalExpr e m with
      | .error k => .error k
      | .ok v => .ok (BV.ofVal w v).toInt
  | .bvUnop w op e, m =>
      match fevalExpr e m with
      | .error k => .error k
      | .ok v => .ok (op.apply w v)
  | .bvBinop w op e₁ e₂, m =>
      match fevalExpr e₁ m with
      | .error k => .error k
      | .ok v₁ =>
          match fevalExpr e₂ m with
          | .error k => .error k
          | .ok v₂ => op.apply w v₁ v₂

def fevalBExpr : BExpr → MState → Except Fault Bool
  | .tt, _ => .ok true
  | .ff, _ => .ok false
  | .intCmp op e₁ e₂, m =>
      match fevalExpr e₁ m with
      | .error k => .error k
      | .ok v₁ =>
          match fevalExpr e₂ m with
          | .error k => .error k
          | .ok v₂ => .ok (op.apply v₁ v₂)
  | .bvCmp w op e₁ e₂, m =>
      match fevalExpr e₁ m with
      | .error k => .error k
      | .ok v₁ =>
          match fevalExpr e₂ m with
          | .error k => .error k
          | .ok v₂ => .ok (op.apply w v₁ v₂)
  | .not b, m =>
      match fevalBExpr b m with
      | .error k => .error k
      | .ok bv => .ok (!bv)
  | .and b₁ b₂, m =>
      match fevalBExpr b₁ m with
      | .error k => .error k
      | .ok false => .ok false
      | .ok true => fevalBExpr b₂ m
  | .or b₁ b₂, m =>
      match fevalBExpr b₁ m with
      | .error k => .error k
      | .ok true => .ok true
      | .ok false => fevalBExpr b₂ m

def fevalArgs : List Expr → MState → Except Fault (List Int)
  | [], _ => .ok []
  | e :: es, m =>
      match fevalExpr e m with
      | .error k => .error k
      | .ok v =>
          match fevalArgs es m with
          | .error k => .error k
          | .ok vs => .ok (v :: vs)

/-! ## The interpreter -/

/-- The fast interpreter: `run`'s algorithm on `MState`. -/
def frun : Nat → ProcTable → Cmd → MState → List Int → MRes
  | 0, _, _, _, _ => .outOfFuel
  | n + 1, F, c, m, hs =>
    match c with
    | .skip => .done (.ok (.ok m), hs)
    | .lassign x e =>
        match fevalExpr e m with
        | .ok v => .done (.ok (.ok (m.updLocal x v)), hs)
        | .error k => .done (.error k, hs)
    | .gassign gx e =>
        match fevalExpr e m with
        | .ok v => .done (.ok (.ok (m.updGVar gx v)), hs)
        | .error k => .done (.error k, hs)
    | .store ga idx val =>
        match fevalExpr idx m with
        | .error k => .done (.error k, hs)
        | .ok i =>
          match fevalExpr val m with
          | .error k => .done (.error k, hs)
          | .ok v =>
            if 0 ≤ i ∧ i.toNat < (m.arr ga).size then
              .done (.ok (.ok (m.store ga i.toNat v)), hs)
            else .done (.error .writeOutOfBounds, hs)
    | .havocL x =>
        match hs with
        | [] => .done (.ok (.ok (m.updLocal x 0)), [])
        | v :: hs' => .done (.ok (.ok (m.updLocal x v)), hs')
    | .havocG gx =>
        match hs with
        | [] => .done (.ok (.ok (m.updGVar gx 0)), [])
        | v :: hs' => .done (.ok (.ok (m.updGVar gx v)), hs')
    | .assert b =>
        match fevalBExpr b m with
        | .ok true => .done (.ok (.ok m), hs)
        | .ok false => .done (.error .assertionFailed, hs)
        | .error k => .done (.error k, hs)
    | .assume b =>
        match fevalBExpr b m with
        | .ok true => .done (.ok (.ok m), hs)
        | .ok false => .blocked
        | .error k => .done (.error k, hs)
    | .ret => .done (.ok (.ret none m), hs)
    | .retv e =>
        match fevalExpr e m with
        | .ok v => .done (.ok (.ret (some v) m), hs)
        | .error k => .done (.error k, hs)
    | .call p args =>
        match fevalArgs args m with
        | .error k => .done (.error k, hs)
        | .ok vs =>
          match F p with
          | none => .done (.error .undefinedProcedure, hs)
          | some proc =>
            -- `m` is dead after these two projections, so the callee owns
            -- the globals and can update its arrays in place.
            let saved := m.loc
            let g := m.glob
            match frun n F proc.body ⟨g, fassignParams proc.params vs⟩ hs with
            | .done (.ok e, hs') => .done (.ok (.ok ⟨e.state.glob, saved⟩), hs')
            | .done (.error k, hs') => .done (.error k, hs')
            | .blocked => .blocked
            | .outOfFuel => .outOfFuel
    | .lcall x p args =>
        match fevalArgs args m with
        | .error k => .done (.error k, hs)
        | .ok vs =>
          match F p with
          | none => .done (.error .undefinedProcedure, hs)
          | some proc =>
            let saved := m.loc
            let g := m.glob
            match frun n F proc.body ⟨g, fassignParams proc.params vs⟩ hs with
            | .done (.ok (.ret (some v) m'), hs') =>
                .done (.ok (.ok ⟨m'.glob, saved.insert x v⟩), hs')
            | .done (.ok (.ret none _), hs') => .done (.error .noReturnValue, hs')
            | .done (.ok (.ok _), hs') => .done (.error .noReturnValue, hs')
            | .done (.error k, hs') => .done (.error k, hs')
            | .blocked => .blocked
            | .outOfFuel => .outOfFuel
    | .seq c₁ c₂ =>
        match frun n F c₁ m hs with
        | .done (.ok (.ok m'), hs') => frun n F c₂ m' hs'
        | .done (.ok (.ret mv m'), hs') => .done (.ok (.ret mv m'), hs')
        | .done (.error k, hs') => .done (.error k, hs')
        | .blocked => .blocked
        | .outOfFuel => .outOfFuel
    | .ite b c₁ c₂ =>
        match fevalBExpr b m with
        | .error k => .done (.error k, hs)
        | .ok true => frun n F c₁ m hs
        | .ok false => frun n F c₂ m hs
    | .whileDo b c =>
        match fevalBExpr b m with
        | .error k => .done (.error k, hs)
        | .ok false => .done (.ok (.ok m), hs)
        | .ok true =>
          match frun n F c m hs with
          | .done (.ok (.ok m'), hs') => frun n F (.whileDo b c) m' hs'
          | .done (.ok (.ret mv m'), hs') => .done (.ok (.ret mv m'), hs')
          | .done (.error k, hs') => .done (.error k, hs')
          | .blocked => .blocked
          | .outOfFuel => .outOfFuel

/-! ## Agreement with the reference interpreter -/

section Proofs

private theorem beq_comm_iff {α : Type} [DecidableEq α] (a b : α) : (a == b) = decide (b = a) := by
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem MState.toState_updLocal (m : MState) (x : Var) (v : Int) :
    (m.updLocal x v).toState = m.toState.updLocal x v := by
  simp only [MState.updLocal, MState.toState, State.updLocal]
  congr 1; funext y
  rw [Std.HashMap.getD_insert, beq_comm_iff]; simp [upd]

theorem MState.toState_updGVar (m : MState) (gx : GVar) (v : Int) :
    (m.updGVar gx v).toState = m.toState.updGVar gx v := by
  simp only [MState.updGVar, MState.toState, MGlob.toGlob, State.updGVar]
  congr 2; funext y
  rw [Std.HashMap.getD_insert, beq_comm_iff]; simp [upd]

theorem MState.toState_store (m : MState) (ga : GAVar) (i : Nat) (v : Int) :
    (m.store ga i v).toState =
      m.toState.updArr ga ((m.toState.glob.arrs ga).set i v) := by
  simp only [MState.store, MState.toState, MGlob.toGlob, State.updArr]
  congr 2; funext a
  rw [Std.HashMap.getD_modify, beq_comm_iff]
  by_cases h : a = ga
  · subst h
    simp only [decide_true, ite_true, upd, Std.HashMap.getD_eq_getD_getElem?]
    cases m.glob.arrs[a]? <;> simp
  · simp [h, upd]

@[simp] theorem MState.toState_arr (m : MState) (ga : GAVar) :
    (m.arr ga).toList = m.toState.glob.arrs ga := rfl

@[simp] theorem MState.toState_arr_length (m : MState) (ga : GAVar) :
    (m.toState.glob.arrs ga).length = (m.arr ga).size := rfl

theorem fassignParams_getD (xs : List Var) (vs : List Int) (y : Var) :
    (fassignParams xs vs).getD y 0 = assignParams xs vs y := by
  induction xs generalizing vs with
  | nil => simp [fassignParams, assignParams]
  | cons x xs ih =>
    cases vs with
    | nil => simp [fassignParams, assignParams]
    | cons v vs =>
      simp only [fassignParams, assignParams, upd]
      rw [Std.HashMap.getD_insert, beq_comm_iff, ih]; simp

theorem calleeEntry_toState (g : MGlob) (proc : Proc) (vs : List Int) :
    calleeEntry g.toGlob proc vs = (MState.mk g (fassignParams proc.params vs)).toState := by
  simp only [calleeEntry, MState.toState]
  congr 1; funext y; rw [fassignParams_getD]

theorem fevalExpr_eq (e : Expr) (m : MState) : fevalExpr e m = evalExpr e m.toState := by
  induction e with
  | lit | lvar | gvar | bvLit => rfl
  | aread ga idx ih =>
    simp only [fevalExpr, evalExpr, ih]
    cases evalExpr idx m.toState with
    | error k => rfl
    | ok i => simp only [← MState.toState_arr, Array.getElem?_toList]; rfl
  | intBinop op e₁ e₂ ih₁ ih₂ => simp only [fevalExpr, evalExpr, ih₁, ih₂]; rfl
  | bvBinop w op e₁ e₂ ih₁ ih₂ => simp only [fevalExpr, evalExpr, ih₁, ih₂]; rfl
  | intUnop _ _ ih | bvCast _ _ ih | bvSCast _ _ ih | bvUnop _ _ _ ih =>
    simp only [fevalExpr, evalExpr, ih]; rfl

theorem fevalBExpr_eq (b : BExpr) (m : MState) : fevalBExpr b m = evalBExpr b m.toState := by
  induction b with
  | tt | ff => rfl
  | intCmp _ e₁ e₂ | bvCmp _ _ e₁ e₂ => simp only [fevalBExpr, evalBExpr, fevalExpr_eq]; rfl
  | not _ ih => simp only [fevalBExpr, evalBExpr, ih]; rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp only [fevalBExpr, evalBExpr, ih₁, ih₂]; rfl

theorem fevalArgs_eq (es : List Expr) (m : MState) : fevalArgs es m = evalArgs es m.toState := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [fevalArgs, evalArgs, fevalExpr_eq, ih]; rfl

/-- The fast interpreter computes exactly what the reference interpreter
    computes on the abstract state. -/
theorem frun_toRes (n : Nat) (F : ProcTable) (c : Cmd) (m : MState) (hs : List Int) :
    (frun n F c m hs).map MRes.toRes = run n F c m.toState hs := by
  induction n generalizing c m hs with
  | zero => rfl
  | succ n ih =>
    cases c with
    | skip => rfl
    | lassign x e =>
      simp only [frun, run, fevalExpr_eq]
      cases evalExpr e m.toState <;>
        simp [Outcome.map, MRes.toRes, MExit.toExit, MState.toState_updLocal]
    | gassign x e =>
      simp only [frun, run, fevalExpr_eq]
      cases evalExpr e m.toState <;>
        simp [Outcome.map, MRes.toRes, MExit.toExit, MState.toState_updGVar]
    | store ga idx val =>
      simp only [frun, run, fevalExpr_eq]
      cases evalExpr idx m.toState with
      | error k => rfl
      | ok i =>
        cases evalExpr val m.toState with
        | error k => rfl
        | ok v =>
          by_cases h0 : 0 ≤ i <;> by_cases h1 : i.toNat < (m.arr ga).size <;>
            simp [h0, h1, Outcome.map, MRes.toRes, MExit.toExit, MState.toState_store]
    | havocL x =>
      cases hs <;> simp [frun, run, Outcome.map, MRes.toRes, MExit.toExit, MState.toState_updLocal]
    | havocG x =>
      cases hs <;> simp [frun, run, Outcome.map, MRes.toRes, MExit.toExit, MState.toState_updGVar]
    | assert b =>
      simp only [frun, run, fevalBExpr_eq]
      rcases evalBExpr b m.toState with _ | _ | _ <;> rfl
    | assume b =>
      simp only [frun, run, fevalBExpr_eq]
      rcases evalBExpr b m.toState with _ | _ | _ <;> rfl
    | ret => rfl
    | retv e =>
      simp only [frun, run, fevalExpr_eq]
      cases evalExpr e m.toState <;> rfl
    | call p args =>
      simp only [frun, run, fevalArgs_eq]
      cases evalArgs args m.toState with
      | error k => rfl
      | ok vs =>
        simp only
        cases F p with
        | none => rfl
        | some proc =>
          simp only
          rw [show m.toState.glob = m.glob.toGlob from rfl, calleeEntry_toState, ← ih]
          rcases frun n F proc.body ⟨m.glob, fassignParams proc.params vs⟩ hs with
            ⟨⟨k⟩ | ⟨e⟩, hs'⟩ | _ | _
          · rfl
          · cases e <;> rfl
          · rfl
          · rfl
    | lcall x p args =>
      simp only [frun, run, fevalArgs_eq]
      cases evalArgs args m.toState with
      | error k => rfl
      | ok vs =>
        simp only
        cases F p with
        | none => rfl
        | some proc =>
          simp only
          rw [show m.toState.glob = m.glob.toGlob from rfl, calleeEntry_toState, ← ih]
          rcases frun n F proc.body ⟨m.glob, fassignParams proc.params vs⟩ hs with
            ⟨⟨k⟩ | ⟨⟨m'⟩ | ⟨_ | v, m'⟩⟩, hs'⟩ | _ | _
          · rfl
          · rfl
          · rfl
          · simp only [Outcome.map, MRes.toRes, MExit.toExit, MState.toState]
            congr 5; funext y
            rw [Std.HashMap.getD_insert, beq_comm_iff]; simp [upd]
          · rfl
          · rfl
    | seq c₁ c₂ =>
      simp only [frun, run, ← ih]
      rcases frun n F c₁ m hs with ⟨⟨k⟩ | ⟨⟨m'⟩ | ⟨mv, m'⟩⟩, hs'⟩ | _ | _ <;>
          first | rfl | exact ih _ _ _
    | ite b c₁ c₂ =>
      simp only [frun, run, fevalBExpr_eq]
      rcases evalBExpr b m.toState with _ | _ | _
      · rfl
      · exact ih _ _ _
      · exact ih _ _ _
    | whileDo b c =>
      simp only [frun, run, fevalBExpr_eq]
      rcases evalBExpr b m.toState with _ | _ | _
      · rfl
      · rfl
      · simp only [← ih]
        rcases frun n F c m hs with ⟨⟨k⟩ | ⟨⟨m'⟩ | ⟨mv, m'⟩⟩, hs'⟩ | _ | _ <;>
          first | rfl | exact ih _ _ _

end Proofs

/-- Soundness of the fast interpreter against `BigStep`. -/
theorem frun_sound {n : Nat} {F : ProcTable} {c : Cmd} {m : MState} {hs hs' : List Int}
    {o : Except Fault MExit} (h : frun n F c m hs = .done (o, hs')) :
    BigStep F c m.toState (match o with | .ok e => .ok e.toExit | .error k => .error k) := by
  have := frun_toRes n F c m hs
  rw [h] at this
  cases o <;> exact run_sound this.symm

theorem frun_sound_error {n F c m hs hs' k} (h : frun n F c m hs = .done (.error k, hs')) :
    BigStep F c m.toState (.error k) := frun_sound h

theorem frun_sound_ok {n F c m hs hs' e} (h : frun n F c m hs = .done (.ok e, hs')) :
    BigStep F c m.toState (.ok e.toExit) := frun_sound h

/-- Completeness of the fast interpreter: every derivation from an
    abstracted machine state is a fast run, for some oracle and fuel. -/
theorem frun_complete {F : ProcTable} {c : Cmd} {m : MState} {o : Except Fault Exit}
    (h : BigStep F c m.toState o) :
    ∃ hs n, ∀ k, n ≤ k → ∃ r, frun k F c m hs = .done r ∧ MRes.toRes r = (o, []) := by
  obtain ⟨hs, n, hn⟩ := run_complete h
  refine ⟨hs, n, fun k hk => ?_⟩
  have := frun_toRes k F c m hs
  rw [hn k hk] at this
  revert this
  cases frun k F c m hs <;> simp [Outcome.map]

end Interp
end LHL
