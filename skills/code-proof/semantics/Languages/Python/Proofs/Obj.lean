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

public import Python.Proofs.Sym

/-!
# Argument trees to heap values and back

`Py.run` converts its `Obj` arguments to values with `Obj.toVals` (allocating
every list on the heap) and converts the result back with `deref`. This file
shows that conversion allocates only on top of the heap, keeps the locals, and
that the values it produces `deref` back to the original trees in any heap that
agrees with the new heap on its indices, given fuel above the trees' nesting
depth (`toVals_spec`, `toVal_spec`, `toVal_list`). It also unfolds `Py.run`
into `Sym.runM` steps (`run_eq`) and gives the `deref` equations for lists and
ints.
-/

@[expose] public section

namespace Py.ObjProofs
open Py

mutual
/-- Nesting depth of a tree: scalars 0, a tuple or list one more than its deepest element. -/
def Obj.depth : Obj → Nat
  | .tuple os => Obj.depthList os + 1
  | .list os => Obj.depthList os + 1
  | _ => 0
/-- The deepest element of a list of trees (0 for the empty list). -/
def Obj.depthList : List Obj → Nat
  | [] => 0
  | o :: os => max (Obj.depth o) (Obj.depthList os)
end

theorem depth_le_depthList {o : Obj} : ∀ {os : List Obj}, o ∈ os → Obj.depth o ≤ Obj.depthList os
  | _ :: os, .head _ => by rw [Obj.depthList]; omega
  | _ :: os, .tail _ h => by have := depth_le_depthList h; rw [Obj.depthList]; omega

/-- Fuel above a tuple's or list's depth leaves fuel above each element's depth. -/
theorem elems_lt {os : List Obj} {n : Nat} (h : Obj.depthList os + 1 < n + 1) :
    ∀ o ∈ os, Obj.depth o < n := fun _ ho => by have := depth_le_depthList ho; omega

/-- deref of a list reference. -/
theorem deref_list (h : Heap) (n a : Nat) :
    deref h (n + 1) (.list a) = (h[a]?).bind fun vs => (vs.mapM (deref h n)).map .list := by
  rw [deref]; rfl

/-- deref of an int. -/
theorem deref_int (h : Heap) (n : Nat) (z : Int) : deref h (n + 1) (.int z) = some (.int z) := by
  rw [deref]

theorem runM_toVals_cons (o : Obj) (os : List Obj) (s : St) :
    Sym.runM (Obj.toVals (o :: os)) s =
      Sym.andThen (Sym.runM (Obj.toVal o) s) fun v s₁ =>
        Sym.andThen (Sym.runM (Obj.toVals os) s₁) fun vs s₂ => (.ok (v :: vs), s₂) := by
  rw [Obj.toVals]; simp only [Sym.runM_bind]; rfl

/-- A scalar converts to itself without touching the state. -/
private theorem scalar {o : Obj} {v : Val} (s : St) (hr : Sym.runM (Obj.toVal o) s = (.ok v, s))
    (hd : ∀ h' n, deref h' (n + 1) v = some o) :
    ∃ v H, Sym.runM (Obj.toVal o) s = (.ok v, { s with heap := s.heap ++ H }) ∧
      ∀ h' : Heap, (∀ i < s.heap.length + H.length, h'[i]? = (s.heap ++ H)[i]?) →
        ∀ n, Obj.depth o < n → deref h' n v = some o :=
  ⟨v, [], by rw [hr]; simp, fun h' _ n _ => by
    cases n with
    | zero => omega
    | succ n => exact hd h' n⟩

mutual
/-- Converting trees allocates only on top of the heap, keeps locals, and the resulting
values denote the trees in any heap that agrees with the new heap on its indices. -/
theorem toVals_spec (os : List Obj) (s : St) :
    ∃ vs H, Sym.runM (Obj.toVals os) s = (.ok vs, { s with heap := s.heap ++ H }) ∧
      vs.length = os.length ∧
      ∀ h' : Heap, (∀ i < s.heap.length + H.length, h'[i]? = (s.heap ++ H)[i]?) →
        ∀ n, (∀ o ∈ os, Obj.depth o < n) → vs.mapM (deref h' n) = some os := by
  match os with
  | [] => exact ⟨[], [], by rw [Obj.toVals]; simp, rfl, fun _ _ _ _ => rfl⟩
  | o :: os =>
    obtain ⟨v, H₁, hr₁, hd₁⟩ := toVal_spec o s
    obtain ⟨vs, H₂, hr₂, hl₂, hd₂⟩ := toVals_spec os { s with heap := s.heap ++ H₁ }
    refine ⟨v :: vs, H₁ ++ H₂, ?_, by simp [hl₂], ?_⟩
    · rw [runM_toVals_cons, hr₁, Sym.andThen_ok, hr₂, Sym.andThen_ok]; simp
    · intro h' hag n hn
      have e₁ : deref h' n v = some o := hd₁ h' (fun i hi => by
        rw [hag i (by simp; omega), ← List.append_assoc,
          List.getElem?_append_left (by simpa using hi)]) n (hn o (by simp))
      have e₂ : vs.mapM (deref h' n) = some os := hd₂ h' (fun i hi => by
        rw [hag i (by simp at hi ⊢; omega), List.append_assoc]) n (fun o ho => hn o (by simp [ho]))
      simp [List.mapM_cons, e₁, e₂]

theorem toVal_spec (o : Obj) (s : St) :
    ∃ v H, Sym.runM (Obj.toVal o) s = (.ok v, { s with heap := s.heap ++ H }) ∧
      ∀ h' : Heap, (∀ i < s.heap.length + H.length, h'[i]? = (s.heap ++ H)[i]?) →
        ∀ n, Obj.depth o < n → deref h' n v = some o := by
  match o with
  | .none => exact scalar s (by rw [Obj.toVal]; rfl) (fun _ _ => by rw [deref])
  | .bool b => exact scalar s (by rw [Obj.toVal]; rfl) (fun _ _ => by rw [deref])
  | .int z => exact scalar s (by rw [Obj.toVal]; rfl) (fun _ _ => by rw [deref])
  | .str x => exact scalar s (by rw [Obj.toVal]; rfl) (fun _ _ => by rw [deref])
  | .tuple os =>
    obtain ⟨vs, H, hr, -, hd⟩ := toVals_spec os s
    refine ⟨.tuple vs, H, ?_, ?_⟩
    · rw [Obj.toVal]; simp only [Sym.runM_bind, hr, Sym.andThen_ok]; rfl
    · intro h' hag n hn
      cases n with
      | zero => omega
      | succ n =>
        rw [Obj.depth] at hn
        rw [deref, hd h' hag n (elems_lt hn)]; rfl
  | .list os =>
    obtain ⟨vs, H, hr, -, hd⟩ := toVals_spec os s
    refine ⟨.list (s.heap.length + H.length), H ++ [vs], ?_, ?_⟩
    · rw [Obj.toVal]; simp only [Sym.runM_bind, hr, Sym.andThen_ok, Sym.runM_alloc]; simp
    · intro h' hag n hn
      cases n with
      | zero => omega
      | succ n =>
        rw [Obj.depth] at hn
        have ha : h'[s.heap.length + H.length]? = some vs := by
          rw [hag _ (by simp)]; simp
        have hag' : ∀ i < s.heap.length + H.length, h'[i]? = (s.heap ++ H)[i]? := fun i hi => by
          rw [hag i (by simp; omega), ← List.append_assoc,
            List.getElem?_append_left (by simpa using hi)]
        rw [deref_list, ha, Option.bind_some, hd h' hag' n (elems_lt hn)]; rfl
end

/-- `toVal` of a list: the list's elements are allocated first, then the list itself, last. -/
theorem toVal_list (os : List Obj) (s : St) :
    ∃ vs H, Sym.runM (Obj.toVal (.list os)) s =
      (.ok (.list (s.heap.length + H.length)), { s with heap := s.heap ++ H ++ [vs] }) ∧
      vs.length = os.length ∧
      ∀ h' : Heap, (∀ i < s.heap.length + H.length, h'[i]? = (s.heap ++ H)[i]?) →
        ∀ n, (∀ o ∈ os, Obj.depth o < n) → vs.mapM (deref h' n) = some os := by
  obtain ⟨vs, H, hr, hl, hd⟩ := toVals_spec os s
  refine ⟨vs, H, ?_, hl, hd⟩
  rw [Obj.toVal]; simp only [Sym.runM_bind, hr, Sym.andThen_ok, Sym.runM_alloc]; simp

/-- `Py.run` unfolded: convert the arguments from the empty state, call, deref the result. -/
theorem run_eq (P : Program) (fuel : Nat) (f : String) (args : List Obj) :
    Py.run P fuel f args =
      match Sym.runM (Obj.toVals args) {} with
      | (.error e, _) => .error e
      | (.ok vs, s₁) => match Sym.runM (callFunc P fuel f vs) s₁ with
        | (.error e, _) => .error e
        | (.ok v, s₂) => match deref s₂.heap fuel v with
          | some o => .ok o
          | none => .error .outOfFuel := by
  have h := Sym.runM_bind (Obj.toVals args) (fun vs => callFunc P fuel f vs) {}
  rw [run]
  simp only [Sym.runM] at h ⊢
  rw [h]
  generalize StateT.run (ExceptT.run (Obj.toVals args)) {} = x
  rcases x with ⟨r, s₁⟩
  rcases r with e | vs
  · rfl
  · simp only [Sym.andThen_ok]
    generalize StateT.run (ExceptT.run (callFunc P fuel f vs)) s₁ = y
    rcases y with ⟨r, s₂⟩
    rcases r <;> rfl

end Py.ObjProofs
