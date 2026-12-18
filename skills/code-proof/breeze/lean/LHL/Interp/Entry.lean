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
  Concrete entry states the kernel can reduce, and refutation of `Holds`
  from one run of `main` in one.

  `entryState` (`LHL.Interp.Program`) builds its entry state from
  `Std.HashMap`s, which the kernel cannot reduce, so a refutation through
  it needs compiled evaluation.  `mkEntry` builds the same kind of state
  from plain functions: global scalars `gv`, array contents `contents`,
  each declared array cut or padded with zeros to the length its size
  expression gives.  `isEntryState_mkEntry` proves it an entry state when
  no array size reads an array (`Program.sizesArrayFree`, implied by
  `WfProgram`).  `entryOf` is the same state for any list of array
  declarations; `LHLConc.Refute` uses it for concurrent programs.

  A refutation runs `main` with the reference interpreter `run`, whose
  `havoc` takes its values from the oracle list `hs`, and closes the run
  by `decide` (or `rfl`):

      theorem f_not_ok : ¬ Holds spec prog :=
        LHL.Interp.not_holds_of_runMain (n := 100) (hs := [7])
          (gv := LHL.Interp.vals [("x", 3)]) (contents := LHL.Interp.arrs [("a", [1, 2])])
          (bad := fun e => decide (e.retVal != some 42)) rfl
          (by simp [spec, LHL.Interp.mkEntry]) (by intro e h; simp [spec] at h ⊢; omega)
          (by decide)

  Untrusted: everything here is proved against `LHL/Core.lean`.
-/
import LHL.Interp.Program

namespace LHL.Interp

/-- `l` cut or padded with zeros to length `n`. -/
def fit (n : Nat) (l : List Int) : List Int :=
  l.take n ++ List.replicate (n - l.length) 0

@[simp] theorem length_fit (n : Nat) (l : List Int) : (fit n l).length = n := by
  simp only [fit, List.length_append, List.length_take, List.length_replicate]
  omega

/-- Global scalars from a list (first binding wins, absent ones `0`). -/
def vals (l : List (GVar × Int)) : GVar → Int :=
  fun g => (l.lookup g).getD 0

/-- Array contents from a list (first binding wins, absent ones empty). -/
def arrs (l : List (GAVar × List Int)) : GAVar → List Int :=
  fun ga => (l.lookup ga).getD []

/-- The length `IsEntryState` gives array `ga` of `arrays` in `σ`. -/
def sizeIn (arrays : List (GAVar × Expr)) (σ : State) (ga : GAVar) : Nat :=
  match findSize arrays ga with
  | some e =>
      match evalExpr e σ with
      | .ok v => v.toNat
      | .error _ => 0
  | none => 0

/-- The entry state with global scalars `gv`, the arrays declared in `arrays`
    filled from `contents` and sized by their declarations (evaluated over
    `gv`), and every local `0`.  Undeclared arrays are empty. -/
def entryOf (arrays : List (GAVar × Expr)) (gv : GVar → Int) (contents : GAVar → List Int) :
    State :=
  let σ₀ : State := { glob := { vars := gv, arrs := fun _ => [] }, loc := fun _ => 0 }
  { glob := { vars := gv, arrs := fun ga => fit (sizeIn arrays σ₀ ga) (contents ga) },
    loc := fun _ => 0 }

/-- `entryOf` meets the shape of `IsEntryState` (and of
    `CProgram.IsEntryState`, the same definition) when no size reads an
    array. -/
theorem entryOf_spec {arrays : List (GAVar × Expr)}
    (hsz : (arrays.all fun p => p.2.readsNoArray) = true) (gv : GVar → Int)
    (contents : GAVar → List Int) :
    ∃ (gv' : GVar → Int) (contents' : GAVar → List Int),
      entryOf arrays gv contents =
        { glob := { vars := gv', arrs := contents' }, loc := fun _ => 0 } ∧
      ∀ ga, (contents' ga).length =
        match findSize arrays ga with
        | some e =>
            match evalExpr e (entryOf arrays gv contents) with
            | .ok v => v.toNat
            | .error _ => 0
        | none => 0 := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  rw [length_fit]
  simp only [sizeIn]
  cases he : findSize arrays ga with
  | none => rfl
  | some e =>
      have hmem : (ga, e) ∈ arrays := by
        clear hsz
        induction arrays with
        | nil => simp [findSize] at he
        | cons hd t ih =>
            obtain ⟨ga', e'⟩ := hd
            simp only [findSize] at he
            split at he
            · cases he; subst_vars; simp
            · exact List.mem_cons_of_mem _ (ih he)
      have hne : e.readsNoArray = true := by
        simp only [List.all_eq_true] at hsz
        exact hsz _ hmem
      simp only
      rw [evalExpr_readsNoArray hne (σ := entryOf arrays gv contents)
        (σ' := { glob := { vars := gv, arrs := fun _ => [] }, loc := fun _ => 0 }) rfl rfl]

/-- The entry state of `prog` with global scalars `gv` and array contents
    `contents`. -/
def mkEntry (prog : Program) (gv : GVar → Int) (contents : GAVar → List Int) : State :=
  entryOf prog.arrays gv contents

theorem isEntryState_mkEntry {prog : Program} (hsz : prog.sizesArrayFree = true)
    (gv : GVar → Int) (contents : GAVar → List Int) :
    IsEntryState prog (mkEntry prog gv contents) :=
  entryOf_spec hsz gv contents

/-- A run of `main` with the reference interpreter; `blocked` if `main` is
    not declared.  Kernel-reducible: no `Std` containers. -/
def runMain (prog : Program) (n : Nat) (σ : State) (hs : List Int) : Res :=
  match findProc prog.procs prog.main with
  | none => .blocked
  | some proc => run n prog.table proc.body σ hs

/-- **Refutation by one run**: a run of `main` from `mkEntry prog gv contents`,
    which the precondition admits, that faults, or ends in an exit `bad`
    flags (and `bad` flags only exits the postcondition rejects), refutes
    `Holds`. -/
theorem not_holds_of_runMain {s : Spec} {prog : Program} {n : Nat} {hs : List Int}
    {gv : GVar → Int} {contents : GAVar → List Int} {bad : Exit → Bool}
    (hsz : prog.sizesArrayFree = true) (hpre : s.pre (mkEntry prog gv contents))
    (hbad : ∀ e, bad e = true → ¬ s.post (mkEntry prog gv contents) e)
    (h : runRefutes (runMain prog n (mkEntry prog gv contents) hs) bad = true) :
    ¬ Holds s prog := by
  unfold runMain at h
  split at h
  · simp [runRefutes] at h
  · exact not_holds_of_runRefutes ‹_› (isEntryState_mkEntry hsz gv contents) hpre hbad h

/-- A run of `main` from `mkEntry prog gv contents` that faults refutes
    `Holds`. -/
theorem not_holds_of_runMain_error {s : Spec} {prog : Program} {n : Nat} {hs hs' : List Int}
    {gv : GVar → Int} {contents : GAVar → List Int} {k : Fault}
    (hsz : prog.sizesArrayFree = true) (hpre : s.pre (mkEntry prog gv contents))
    (h : runMain prog n (mkEntry prog gv contents) hs = .done (.error k, hs')) :
    ¬ Holds s prog :=
  not_holds_of_runMain (bad := fun _ => false) hsz hpre (by simp) (by rw [h]; rfl)

/-- A run of `main` from `mkEntry prog gv contents` that ends in an exit the
    postcondition rejects refutes `Holds`. -/
theorem not_holds_of_runMain_post {s : Spec} {prog : Program} {n : Nat} {hs hs' : List Int}
    {gv : GVar → Int} {contents : GAVar → List Int} {e : Exit}
    (hsz : prog.sizesArrayFree = true) (hpre : s.pre (mkEntry prog gv contents))
    (h : runMain prog n (mkEntry prog gv contents) hs = .done (.ok e, hs'))
    (hpost : ¬ s.post (mkEntry prog gv contents) e) : ¬ Holds s prog := by
  unfold runMain at h
  split at h
  · cases h
  · exact not_holds_of_run_post ‹_› (isEntryState_mkEntry hsz gv contents) hpre h hpost

end LHL.Interp
