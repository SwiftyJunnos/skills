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
  Shared evaluation lemmas (untrusted; nothing is trusted beyond
  `LHL/Core.lean`).

  Namespace `LHL.Lib`, as `LHL/Lib/Data.lean`.  Plain theorems, no
  attribute: each method tags the ones it wants into its own simp set.

  * **Evaluation.**  One equation per `Expr`/`BExpr` constructor, so that a
    rewrite unfolds one layer at a time: compound forms through
    `Except.bind` (`bind_ok`/`bind_error` finish the job once the operands
    are known).  An array read gives `l[i.toNat]?.getD 0`, the normal form
    of `LHL/Lib/Data.lean`, under its bounds (`evalExpr_aread_of_lt`) and
    faults outside them.  Literals and casts give their value as an `Int`
    formula directly (`n % 2 ^ w`, `v.bmod (2 ^ w)`); operators give
    `op.apply`, which the `Data` lemmas compute.
  * **Short circuit.**  `&&?`, `||?`, `!?` compared to a truth value, or
    asked to evaluate, become statements on their operands; the right
    operand is constrained only where it is evaluated.
  * **Calls.**  `assignParams_cons'` (for every argument list, `[]`
    included), the value of a parameter, `calleeEntry` projections.
  * **Entry states.**  Locals are `0` (`entry_loc`); a declared array has
    the length its size expression gives (`entry_length`), and
    `entry_lengths` states all of them at once over `prog.arrays`
    (`ArrayLengths`), which `simp only [ArrayLengths, sizeVal, …]` turns
    into one equation per array of a concrete program.
-/

import LHL.Lib.Data

namespace LHL.Lib

/-! ## `Except` -/

theorem bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a : Except ε α).bind f = f a := rfl

theorem bind_error {ε α β : Type} (k : ε) (f : α → Except ε β) :
    (Except.error k : Except ε α).bind f = .error k := rfl

theorem ite_bind {ε α β : Type} (c : Prop) [Decidable c] (a b : Except ε α)
    (f : α → Except ε β) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by
  split <;> rfl

/-! ## Expressions -/

section Eval

variable {σ : State}

theorem evalExpr_lit {n : Int} : evalExpr (.lit n) σ = .ok n := rfl

theorem evalExpr_lvar {x : Var} : evalExpr (.lvar x) σ = .ok (σ.loc x) := rfl

theorem evalExpr_gvar {gx : GVar} : evalExpr (.gvar gx) σ = .ok (σ.glob.vars gx) := rfl

/-- An array read: the value in the normal form inside the bounds, a fault
    outside. -/
theorem evalExpr_aread {ga : GAVar} {idx : Expr} :
    evalExpr (.aread ga idx) σ = (evalExpr idx σ).bind fun i =>
      if 0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length then
        .ok ((σ.glob.arrs ga)[i.toNat]?.getD 0)
      else .error .readOutOfBounds := by
  cases h : evalExpr idx σ with
  | error k => simp [evalExpr, h, bind_error]
  | ok i =>
      by_cases h0 : 0 ≤ i
      · by_cases hlt : i.toNat < (σ.glob.arrs ga).length
        · simp [evalExpr, h, h0, hlt, bind_ok]
        · simp [evalExpr, h, h0, hlt, bind_ok]
      · simp [evalExpr, h, h0, bind_ok]

theorem evalExpr_aread_of_lt {ga : GAVar} {idx : Expr} {i : Int}
    (hi : evalExpr idx σ = .ok i) (h0 : 0 ≤ i) (hlt : i.toNat < (σ.glob.arrs ga).length) :
    evalExpr (.aread ga idx) σ = .ok ((σ.glob.arrs ga)[i.toNat]?.getD 0) := by
  simp [evalExpr_aread, hi, h0, hlt, bind_ok]

theorem evalExpr_aread_of_neg {ga : GAVar} {idx : Expr} {i : Int}
    (hi : evalExpr idx σ = .ok i) (h : i < 0) :
    evalExpr (.aread ga idx) σ = .error .readOutOfBounds := by
  simp only [evalExpr_aread, hi, bind_ok]
  simp only [ite_eq_right_iff, reduceCtorEq, imp_false]; omega

theorem evalExpr_aread_of_le {ga : GAVar} {idx : Expr} {i : Int}
    (hi : evalExpr idx σ = .ok i) (h : (σ.glob.arrs ga).length ≤ i.toNat) :
    evalExpr (.aread ga idx) σ = .error .readOutOfBounds := by
  simp only [evalExpr_aread, hi, bind_ok]
  simp only [ite_eq_right_iff, reduceCtorEq, imp_false]; omega

theorem evalExpr_aread_of_error {ga : GAVar} {idx : Expr} {k : Fault}
    (hi : evalExpr idx σ = .error k) :
    evalExpr (.aread ga idx) σ = .error k := by
  simp only [evalExpr_aread, hi, bind_error]

theorem evalExpr_intBinop {op : IntBinOp} {e₁ e₂ : Expr} :
    evalExpr (.intBinop op e₁ e₂) σ =
      (evalExpr e₁ σ).bind fun v₁ => (evalExpr e₂ σ).bind fun v₂ => op.apply v₁ v₂ := by
  simp only [evalExpr]; cases evalExpr e₁ σ <;> cases evalExpr e₂ σ <;> rfl

theorem evalExpr_intUnop {op : IntUnOp} {e : Expr} :
    evalExpr (.intUnop op e) σ = (evalExpr e σ).bind fun v => .ok (op.apply v) := by
  simp only [evalExpr]; cases evalExpr e σ <;> rfl

theorem evalExpr_bvLit {w : Nat} {n : Int} : evalExpr (.bvLit w n) σ = .ok (n % 2 ^ w) := by
  simp only [evalExpr, val_ofVal]

theorem evalExpr_bvCast {w : Nat} {e : Expr} :
    evalExpr (.bvCast w e) σ = (evalExpr e σ).bind fun v => .ok (v % 2 ^ w) := by
  simp only [evalExpr, val_ofVal]; cases evalExpr e σ <;> rfl

theorem evalExpr_bvSCast {w : Nat} {e : Expr} :
    evalExpr (.bvSCast w e) σ = (evalExpr e σ).bind fun v => .ok (v.bmod (2 ^ w)) := by
  simp only [evalExpr, toInt_ofVal]; cases evalExpr e σ <;> rfl

theorem evalExpr_bvUnop {w : Nat} {op : BvUnOp} {e : Expr} :
    evalExpr (.bvUnop w op e) σ = (evalExpr e σ).bind fun v => .ok (op.apply w v) := by
  simp only [evalExpr]; cases evalExpr e σ <;> rfl

theorem evalExpr_bvBinop {w : Nat} {op : BvBinOp} {e₁ e₂ : Expr} :
    evalExpr (.bvBinop w op e₁ e₂) σ =
      (evalExpr e₁ σ).bind fun v₁ => (evalExpr e₂ σ).bind fun v₂ => op.apply w v₁ v₂ := by
  simp only [evalExpr]; cases evalExpr e₁ σ <;> cases evalExpr e₂ σ <;> rfl

theorem evalArgs_nil : evalArgs [] σ = .ok [] := rfl

theorem evalArgs_cons {e : Expr} {es : List Expr} :
    evalArgs (e :: es) σ =
      (evalExpr e σ).bind fun v => (evalArgs es σ).bind fun vs => .ok (v :: vs) := by
  simp only [evalArgs]; cases evalExpr e σ <;> cases evalArgs es σ <;> rfl

/-! ## Boolean expressions -/

theorem evalBExpr_tt : evalBExpr .tt σ = .ok true := rfl

theorem evalBExpr_ff : evalBExpr .ff σ = .ok false := rfl

theorem evalBExpr_intCmp {op : IntCmpOp} {e₁ e₂ : Expr} :
    evalBExpr (.intCmp op e₁ e₂) σ =
      (evalExpr e₁ σ).bind fun v₁ => (evalExpr e₂ σ).bind fun v₂ => .ok (op.apply v₁ v₂) := by
  simp only [evalBExpr]; cases evalExpr e₁ σ <;> cases evalExpr e₂ σ <;> rfl

theorem evalBExpr_bvCmp {w : Nat} {op : BvCmpOp} {e₁ e₂ : Expr} :
    evalBExpr (.bvCmp w op e₁ e₂) σ =
      (evalExpr e₁ σ).bind fun v₁ => (evalExpr e₂ σ).bind fun v₂ => .ok (op.apply w v₁ v₂) := by
  simp only [evalBExpr]; cases evalExpr e₁ σ <;> cases evalExpr e₂ σ <;> rfl

theorem evalBExpr_not {b : BExpr} :
    evalBExpr (.not b) σ = (evalBExpr b σ).bind fun bv => .ok (!bv) := by
  simp only [evalBExpr]; cases evalBExpr b σ <;> rfl

theorem evalBExpr_and {b₁ b₂ : BExpr} :
    evalBExpr (.and b₁ b₂) σ =
      (evalBExpr b₁ σ).bind fun bv => if bv = true then evalBExpr b₂ σ else .ok false := by
  cases h : evalBExpr b₁ σ with
  | error k => simp [evalBExpr, h, bind_error]
  | ok bv => cases bv <;> simp [evalBExpr, h, bind_ok]

theorem evalBExpr_or {b₁ b₂ : BExpr} :
    evalBExpr (.or b₁ b₂) σ =
      (evalBExpr b₁ σ).bind fun bv => if bv = true then .ok true else evalBExpr b₂ σ := by
  cases h : evalBExpr b₁ σ with
  | error k => simp [evalBExpr, h, bind_error]
  | ok bv => cases bv <;> simp [evalBExpr, h, bind_ok]

/-! ### Short circuit -/

/-- `!?` compared to a truth value: its operand compared to the negation. -/
theorem evalBExpr_not_eq {b : BExpr} {bv : Bool} :
    evalBExpr (.not b) σ = .ok bv ↔ evalBExpr b σ = .ok (!bv) := by
  simp only [evalBExpr]
  split <;> rename_i h <;> simp [h]

/-- `&&?` is true iff both operands are. -/
theorem evalBExpr_and_eq_true {b₁ b₂ : BExpr} :
    evalBExpr (.and b₁ b₂) σ = .ok true ↔
      evalBExpr b₁ σ = .ok true ∧ evalBExpr b₂ σ = .ok true := by
  simp only [evalBExpr]
  split <;> rename_i h <;> simp [h]

/-- `&&?` is false iff the left operand is, or it is true and the right
    one false. -/
theorem evalBExpr_and_eq_false {b₁ b₂ : BExpr} :
    evalBExpr (.and b₁ b₂) σ = .ok false ↔
      evalBExpr b₁ σ = .ok false ∨ (evalBExpr b₁ σ = .ok true ∧ evalBExpr b₂ σ = .ok false) := by
  simp only [evalBExpr]
  split <;> rename_i h <;> simp [h]

/-- `||?` is true iff the left operand is, or it is false and the right one
    true. -/
theorem evalBExpr_or_eq_true {b₁ b₂ : BExpr} :
    evalBExpr (.or b₁ b₂) σ = .ok true ↔
      evalBExpr b₁ σ = .ok true ∨ (evalBExpr b₁ σ = .ok false ∧ evalBExpr b₂ σ = .ok true) := by
  simp only [evalBExpr]
  split <;> rename_i h <;> simp [h]

/-- `||?` is false iff both operands are. -/
theorem evalBExpr_or_eq_false {b₁ b₂ : BExpr} :
    evalBExpr (.or b₁ b₂) σ = .ok false ↔
      evalBExpr b₁ σ = .ok false ∧ evalBExpr b₂ σ = .ok false := by
  simp only [evalBExpr]
  split <;> rename_i h <;> simp [h]

/-- `!?` evaluates iff its operand does. -/
theorem evalBExpr_not_defined {b : BExpr} :
    (∃ bv, evalBExpr (.not b) σ = .ok bv) ↔ ∃ bv, evalBExpr b σ = .ok bv := by
  simp only [evalBExpr]
  split <;> rename_i h <;> simp [h]

/-- `&&?` evaluates iff its left operand does, and its right one does where
    the left one is true. -/
theorem evalBExpr_and_defined {b₁ b₂ : BExpr} :
    (∃ bv, evalBExpr (.and b₁ b₂) σ = .ok bv) ↔
      (∃ bv, evalBExpr b₁ σ = .ok bv) ∧
        (evalBExpr b₁ σ = .ok true → ∃ bv, evalBExpr b₂ σ = .ok bv) := by
  simp only [evalBExpr]
  split <;> rename_i h <;> simp [h]

/-- `||?` evaluates iff its left operand does, and its right one does where
    the left one is false. -/
theorem evalBExpr_or_defined {b₁ b₂ : BExpr} :
    (∃ bv, evalBExpr (.or b₁ b₂) σ = .ok bv) ↔
      (∃ bv, evalBExpr b₁ σ = .ok bv) ∧
        (evalBExpr b₁ σ = .ok false → ∃ bv, evalBExpr b₂ σ = .ok bv) := by
  simp only [evalBExpr]
  split <;> rename_i h <;> simp [h]

theorem evalBExpr_and_of_true {b₁ b₂ : BExpr} (h : evalBExpr b₁ σ = .ok true) :
    evalBExpr (.and b₁ b₂) σ = evalBExpr b₂ σ := by
  simp only [evalBExpr, h]

theorem evalBExpr_and_of_false {b₁ b₂ : BExpr} (h : evalBExpr b₁ σ = .ok false) :
    evalBExpr (.and b₁ b₂) σ = .ok false := by
  simp only [evalBExpr, h]

theorem evalBExpr_and_of_error {b₁ b₂ : BExpr} {k : Fault} (h : evalBExpr b₁ σ = .error k) :
    evalBExpr (.and b₁ b₂) σ = .error k := by
  simp only [evalBExpr, h]

theorem evalBExpr_or_of_true {b₁ b₂ : BExpr} (h : evalBExpr b₁ σ = .ok true) :
    evalBExpr (.or b₁ b₂) σ = .ok true := by
  simp only [evalBExpr, h]

theorem evalBExpr_or_of_false {b₁ b₂ : BExpr} (h : evalBExpr b₁ σ = .ok false) :
    evalBExpr (.or b₁ b₂) σ = evalBExpr b₂ σ := by
  simp only [evalBExpr, h]

theorem evalBExpr_or_of_error {b₁ b₂ : BExpr} {k : Fault} (h : evalBExpr b₁ σ = .error k) :
    evalBExpr (.or b₁ b₂) σ = .error k := by
  simp only [evalBExpr, h]

end Eval

/-! ## Calls -/

section Calls

theorem assignParams_nil (vs : List Int) : assignParams [] vs = fun _ => 0 := by
  cases vs <;> rfl

theorem assignParams_nil_right (xs : List Var) : assignParams xs [] = fun _ => 0 := by
  cases xs <;> rfl

theorem assignParams_cons_cons (x : Var) (xs : List Var) (v : Int) (vs : List Int) :
    assignParams (x :: xs) (v :: vs) = upd (assignParams xs vs) x v := rfl

/-- Binding one more parameter, for any argument list: a missing argument
    binds `0`, which is what the all-zero locals already read. -/
theorem assignParams_cons' (x : Var) (xs : List Var) (vs : List Int) :
    assignParams (x :: xs) vs = upd (assignParams xs vs.tail) x (vs.headD 0) := by
  cases vs with
  | nil =>
      funext y
      simp [assignParams, assignParams_nil_right, upd]
  | cons v vs => rfl

/-- A local that is not a parameter reads `0`. -/
theorem assignParams_of_not_mem {xs : List Var} {vs : List Int} {y : Var} (h : y ∉ xs) :
    assignParams xs vs y = 0 := by
  induction xs generalizing vs with
  | nil => simp [assignParams_nil]
  | cons x xs ih =>
      simp only [List.mem_cons, not_or] at h
      rw [assignParams_cons', upd_other h.1, ih h.2]

/-- The `k`-th parameter (of a list without repetition) reads the `k`-th
    argument, `0` if there is none. -/
theorem assignParams_getElem {xs : List Var} {vs : List Int} (hnd : xs.Nodup) {k : Nat}
    (hk : k < xs.length) : assignParams xs vs xs[k] = vs[k]?.getD 0 := by
  induction xs generalizing vs k with
  | nil => simp at hk
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      cases k with
      | zero => rw [assignParams_cons']; cases vs <;> simp [upd_same]
      | succ k =>
          have hk' : k < xs.length := by simpa using hk
          have hne : xs[k] ≠ x := fun h => hnd.1 (h ▸ List.getElem_mem hk')
          simp only [List.getElem_cons_succ]
          rw [assignParams_cons', upd_other hne, ih hnd.2 hk']
          cases vs <;> simp

theorem calleeEntry_glob (γ : GlobalState) (proc : Proc) (vs : List Int) :
    (calleeEntry γ proc vs).glob = γ := rfl

theorem calleeEntry_loc (γ : GlobalState) (proc : Proc) (vs : List Int) :
    (calleeEntry γ proc vs).loc = assignParams proc.params vs := rfl

end Calls

/-! ## Entry states -/

section Entry

variable {prog : Program} {σ₀ : State}

/-- The length a size expression gives an array in state `σ` (as in
    `IsEntryState`: a faulting size gives `0`, a negative one `0`). -/
def sizeVal (σ : State) (e : Expr) : Nat :=
  match evalExpr e σ with
  | .ok v => v.toNat
  | .error _ => 0

theorem sizeVal_of_ok {σ : State} {e : Expr} {v : Int} (h : evalExpr e σ = .ok v) :
    sizeVal σ e = v.toNat := by
  simp [sizeVal, h]

theorem sizeVal_of_error {σ : State} {e : Expr} {k : Fault} (h : evalExpr e σ = .error k) :
    sizeVal σ e = 0 := by
  simp [sizeVal, h]

/-- On an entry state every local is `0`. -/
theorem entry_loc (h : IsEntryState prog σ₀) : σ₀.loc = fun _ => 0 := by
  obtain ⟨gv, contents, rfl, -⟩ := h
  rfl

/-- The length of any array on an entry state. -/
theorem entry_length_eq (h : IsEntryState prog σ₀) (ga : GAVar) :
    (σ₀.glob.arrs ga).length =
      match findSize prog.arrays ga with
      | some e => sizeVal σ₀ e
      | none => 0 := by
  obtain ⟨gv, contents, hσ, hlen⟩ := h
  have := hlen ga
  subst hσ
  exact this

/-- A declared array has the length its size expression evaluates to. -/
theorem entry_length (h : IsEntryState prog σ₀) {ga : GAVar} {e : Expr}
    (hs : findSize prog.arrays ga = some e) {v : Int} (hv : evalExpr e σ₀ = .ok v) :
    (σ₀.glob.arrs ga).length = v.toNat := by
  rw [entry_length_eq h ga, hs]
  exact sizeVal_of_ok hv

/-- An undeclared array is empty. -/
theorem entry_length_of_none (h : IsEntryState prog σ₀) {ga : GAVar}
    (hs : findSize prog.arrays ga = none) : (σ₀.glob.arrs ga).length = 0 := by
  rw [entry_length_eq h ga, hs]

theorem findSize_of_mem {arrays : List (GAVar × Expr)} (hnd : (arrays.map Prod.fst).Nodup)
    {p : GAVar × Expr} (hp : p ∈ arrays) : findSize arrays p.1 = some p.2 := by
  induction arrays with
  | nil => simp at hp
  | cons q t ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [findSize]
      · have hne : q.1 ≠ p.1 := fun h => hnd.1 ⟨p, hp, h.symm⟩
        simp only [findSize, hne, ite_false]
        exact ih hnd.2 hp

/-- The lengths of a list of array declarations, one conjunct per
    declaration: `simp only [ArrayLengths]` unfolds it on a concrete list. -/
def ArrayLengths (σ : State) : List (GAVar × Expr) → Prop
  | [] => True
  | (ga, e) :: t => (σ.glob.arrs ga).length = sizeVal σ e ∧ ArrayLengths σ t

theorem arrayLengths_iff {σ : State} {arrays : List (GAVar × Expr)} :
    ArrayLengths σ arrays ↔ ∀ p ∈ arrays, (σ.glob.arrs p.1).length = sizeVal σ p.2 := by
  induction arrays with
  | nil => simp [ArrayLengths]
  | cons q t ih => obtain ⟨ga, e⟩ := q; simp [ArrayLengths, ih]

/-- All the declared arrays' lengths at once (array names without
    repetition, as `WfProgram` requires; `by decide` on a concrete
    program).  On a concrete program, `simp only [ArrayLengths, sizeVal,
    evalExpr, …]` gives one length equation per array. -/
theorem entry_lengths (h : IsEntryState prog σ₀) (hnd : (prog.arrays.map Prod.fst).Nodup) :
    ArrayLengths σ₀ prog.arrays := by
  rw [arrayLengths_iff]
  intro p hp
  rw [entry_length_eq h p.1, findSize_of_mem hnd hp]

end Entry

end LHL.Lib
