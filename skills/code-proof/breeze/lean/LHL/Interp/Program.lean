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
  Program-level entry points: concrete entry states (proved to satisfy
  `IsEntryState`), running `main` or one procedure with the fast
  interpreter, and the fast refutation lemmas (`not_holds_of_exec_*`,
  `not_procHolds_of_execProc_*`): a fast run that faults, or ends in an
  exit the postcondition rejects, refutes `Holds` (resp. `ProcHolds`).
  The refutation lemmas on the reference interpreter `run` (and
  `runRefutes`) are in `LHL.Interp.Sound`.

  Untrusted: everything here is proved against `LHL/Core.lean`.
-/
import LHL.Interp.Fast
import LHL.Wf

namespace LHL.Interp

/-! ## Procedure tables -/

/-- A hash table of procedures; the first declaration of a name wins, as in
    `findProc`. -/
def procMap : List (PName × Proc) → Std.HashMap PName Proc
  | [] => ∅
  | (p, proc) :: t => (procMap t).insert p proc

/-- The procedure table through `procMap`: equal to `tableOf`
    (`fastTable_eq`), with hashed lookups. -/
def fastTable (procs : List (PName × Proc)) : ProcTable :=
  let tbl := procMap procs
  fun p => tbl[p]?

private theorem beq_comm_iff' {α : Type} [DecidableEq α] (a b : α) :
    (a == b) = decide (b = a) := by
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem fastTable_eq (procs : List (PName × Proc)) : fastTable procs = tableOf procs := by
  funext p
  induction procs with
  | nil => simp [fastTable, procMap, tableOf, findProc]
  | cons hd t ih =>
    obtain ⟨p', proc⟩ := hd
    simp only [fastTable, procMap, tableOf, findProc] at ih ⊢
    rw [Std.HashMap.getElem?_insert, beq_comm_iff', ih]
    by_cases h : p' = p
    · subst h; simp
    · simp [h, Ne.symm h]

/-! ## Global states from lists -/

/-- Global scalars from a list; the first binding of a name wins, absent
    names read `0`. -/
def mkVars : List (GVar × Int) → Std.HashMap GVar Int
  | [] => ∅
  | (g, v) :: t => (mkVars t).insert g v

/-- Arrays from a list; the first binding of a name wins, absent names are
    empty. -/
def mkArrs : List (GAVar × Array Int) → Std.HashMap GAVar (Array Int)
  | [] => ∅
  | (a, v) :: t => (mkArrs t).insert a v

/-- A concrete global state from lists of scalar values and arrays. -/
def MGlob.ofLists (gvals : List (GVar × Int)) (arrs : List (GAVar × Array Int)) : MGlob :=
  ⟨mkVars gvals, mkArrs arrs⟩

theorem mkVars_getD (l : List (GVar × Int)) (g : GVar) :
    (mkVars l).getD g 0 = (l.lookup g).getD 0 := by
  induction l with
  | nil => simp [mkVars]
  | cons hd t ih =>
    obtain ⟨g', v⟩ := hd
    simp only [mkVars, List.lookup]
    rw [Std.HashMap.getD_insert, ih]
    by_cases h : g' = g
    · subst h; simp
    · have h' : (g == g') = false := by simp [Ne.symm h]
      simp [h, h']

/-! ## Entry states of a program -/

/-- An expression that reads no array (its value depends only on global
    scalars and locals). -/
def _root_.LHL.Expr.readsNoArray : Expr → Bool
  | .aread _ _ => false
  | .intBinop _ a b => a.readsNoArray && b.readsNoArray
  | .bvBinop _ _ a b => a.readsNoArray && b.readsNoArray
  | .intUnop _ a => a.readsNoArray
  | .bvCast _ a => a.readsNoArray
  | .bvSCast _ a => a.readsNoArray
  | .bvUnop _ _ a => a.readsNoArray
  | .lit _ | .lvar _ | .gvar _ | .bvLit _ _ => true

/-- Every array size reads no array (implied by `WfProgram`). -/
def _root_.LHL.Program.sizesArrayFree (prog : Program) : Bool :=
  prog.arrays.all fun p => p.2.readsNoArray

theorem evalExpr_readsNoArray {e : Expr} (h : e.readsNoArray = true) {σ σ' : State}
    (hv : σ.glob.vars = σ'.glob.vars) (hl : σ.loc = σ'.loc) : evalExpr e σ = evalExpr e σ' := by
  induction e with
  | aread => simp [Expr.readsNoArray] at h
  | lit | bvLit => rfl
  | lvar x => simp [evalExpr, hl]
  | gvar x => simp [evalExpr, hv]
  | intBinop _ _ _ ih₁ ih₂ | bvBinop _ _ _ _ ih₁ ih₂ =>
    simp only [Expr.readsNoArray, Bool.and_eq_true] at h
    simp only [evalExpr, ih₁ h.1, ih₂ h.2]
  | intUnop _ _ ih | bvCast _ _ ih | bvSCast _ _ ih | bvUnop _ _ _ ih =>
    simp only [Expr.readsNoArray] at h
    simp only [evalExpr, ih h]

theorem _root_.LHL.WfExpr.readsNoArray {LV GV} {e : Expr} (h : WfExpr LV GV [] e) :
    e.readsNoArray = true := by
  induction h <;> simp_all [Expr.readsNoArray]

theorem _root_.LHL.Program.sizesArrayFree_of_wf {prog : Program} (h : WfProgram prog) :
    prog.sizesArrayFree = true := by
  simp only [Program.sizesArrayFree, List.all_eq_true]
  intro p hp
  exact (h.sizes p.1 p.2 hp).1.readsNoArray

/-- `n` elements: the first ones of `a`, then zeros. -/
def fitArray (n : Nat) (a : Array Int) : Array Int :=
  Array.ofFn (n := n) fun i => a.getD i 0

/-- The array given for `ga`, or empty. -/
def lookupArr (contents : List (GAVar × Array Int)) (ga : GAVar) : Array Int :=
  (contents.lookup ga).getD #[]

/-- The length a size evaluation gives (`IsEntryState`'s reading). -/
def sizeOf (r : Except Fault Int) : Nat :=
  match r with
  | .ok v => v.toNat
  | .error _ => 0

/-- The declared arrays, each with the length its size evaluates to over
    the global scalars `vars`, filled from `contents` (truncated, or padded
    with zeros).  First declaration wins. -/
def entryArrs (vars : Std.HashMap GVar Int) (contents : List (GAVar × Array Int)) :
    List (GAVar × Expr) → Std.HashMap GAVar (Array Int)
  | [] => ∅
  | (ga, e) :: t =>
    (entryArrs vars contents t).insert ga
      (fitArray (sizeOf (fevalExpr e ⟨⟨vars, ∅⟩, ∅⟩)) (lookupArr contents ga))

/-- The concrete entry state of `prog`: global scalars from `gvals`
    (absent ones `0`), declared arrays sized by their declarations and
    filled from `contents`, no locals (all read `0`). -/
def entryState (prog : Program) (gvals : List (GVar × Int))
    (contents : List (GAVar × Array Int)) : MState :=
  let vars := mkVars gvals
  ⟨⟨vars, entryArrs vars contents prog.arrays⟩, ∅⟩

@[simp] theorem entryState_loc (prog gvals contents x) :
    (entryState prog gvals contents).toState.loc x = 0 := by
  simp [entryState, MState.toState]

@[simp] theorem entryState_vars (prog gvals contents g) :
    (entryState prog gvals contents).toState.glob.vars g = (gvals.lookup g).getD 0 := by
  simp [entryState, MState.toState, MGlob.toGlob, mkVars_getD]

theorem entryArrs_getD (vars : Std.HashMap GVar Int) (contents : List (GAVar × Array Int))
    (l : List (GAVar × Expr)) (ga : GAVar) :
    (entryArrs vars contents l).getD ga #[] =
      match findSize l ga with
      | some e => fitArray (sizeOf (fevalExpr e ⟨⟨vars, ∅⟩, ∅⟩)) (lookupArr contents ga)
      | none => #[] := by
  induction l with
  | nil => simp [entryArrs, findSize]
  | cons hd t ih =>
    obtain ⟨ga', e⟩ := hd
    simp only [entryArrs, findSize]
    rw [Std.HashMap.getD_insert, ih]
    by_cases h : ga' = ga
    · subst h; simp
    · simp [h]

/-- The arrays of the entry state, by declaration. -/
theorem entryState_arrs (prog gvals contents ga) :
    (entryState prog gvals contents).toState.glob.arrs ga =
      match findSize prog.arrays ga with
      | some e =>
        (fitArray (sizeOf (fevalExpr e ⟨⟨mkVars gvals, ∅⟩, ∅⟩)) (lookupArr contents ga)).toList
      | none => [] := by
  simp only [entryState, MState.toState, MGlob.toGlob, entryArrs_getD]
  split <;> rfl

private theorem findSize_mem {l : List (GAVar × Expr)} {ga e} (h : findSize l ga = some e) :
    (ga, e) ∈ l := by
  induction l with
  | nil => simp [findSize] at h
  | cons hd t ih =>
    obtain ⟨ga', e'⟩ := hd
    simp only [findSize] at h
    split at h
    · cases h; subst_vars; simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- The concrete entry state is an entry state of the program, when no
    array size reads an array (`sizesArrayFree_of_wf`). -/
theorem isEntryState_entryState {prog : Program} (hsz : prog.sizesArrayFree = true)
    (gvals : List (GVar × Int)) (contents : List (GAVar × Array Int)) :
    IsEntryState prog (entryState prog gvals contents).toState := by
  refine ⟨(entryState prog gvals contents).toState.glob.vars,
    (entryState prog gvals contents).toState.glob.arrs, ?_, fun ga => ?_⟩
  · simp only [MState.toState]
    congr 1; funext x; simp [entryState]
  · rw [entryState_arrs]
    simp only [Program.sizesArrayFree, List.all_eq_true] at hsz
    cases he : findSize prog.arrays ga with
    | none => rfl
    | some e =>
      have hne : e.readsNoArray = true := hsz _ (findSize_mem he)
      simp only [Array.length_toList, fitArray, Array.size_ofFn, sizeOf, fevalExpr_eq]
      rw [evalExpr_readsNoArray (σ := MState.toState ⟨⟨mkVars gvals, ∅⟩, ∅⟩)
        (σ' := (entryState prog gvals contents).toState) hne rfl rfl]
      cases evalExpr e (entryState prog gvals contents).toState <;> rfl

/-! ## Running a program -/

/-- Run `main` from the concrete entry state with the fast interpreter.
    `blocked` if `main` is not declared. -/
def _root_.LHL.Program.exec (prog : Program) (fuel : Nat) (gvals : List (GVar × Int))
    (contents : List (GAVar × Array Int)) (hs : List Int := []) : MRes :=
  match findProc prog.procs prog.main with
  | none => .blocked
  | some proc => frun fuel (fastTable prog.procs) proc.body (entryState prog gvals contents) hs

/-- Run procedure `p` of `procs` on the global state `g` and arguments
    `vs` (the entry state of a call).  `blocked` if `p` is not declared or
    the arity differs. -/
def execProc (procs : List (PName × Proc)) (p : PName) (g : MGlob) (vs : List Int)
    (fuel : Nat) (hs : List Int := []) : MRes :=
  let F := fastTable procs
  match F p with
  | none => .blocked
  | some proc =>
    if vs.length = proc.params.length then
      frun fuel F proc.body ⟨g, fassignParams proc.params vs⟩ hs
    else .blocked

/-! ## Refuting `Holds` with the fast interpreter -/

section Refute

variable {s : Spec} {prog : Program} {proc : Proc} {σ₀ : State}

private theorem exec_inv {n gvals contents hs r}
    (h : prog.exec n gvals contents hs = .done r) :
    ∃ proc, findProc prog.procs prog.main = some proc ∧
      frun n prog.table proc.body (entryState prog gvals contents) hs = .done r := by
  unfold Program.exec at h
  split at h
  · cases h
  · rename_i proc hproc
    rw [fastTable_eq] at h
    exact ⟨proc, hproc, h⟩

/-- A fast run of `main` from a concrete entry state the precondition
    admits that faults refutes `Holds`. -/
theorem not_holds_of_exec_error {n gvals contents hs hs' k}
    (hsz : prog.sizesArrayFree = true) (hpre : s.pre (entryState prog gvals contents).toState)
    (h : prog.exec n gvals contents hs = .done (.error k, hs')) : ¬ Holds s prog := by
  obtain ⟨proc, hmain, hrun⟩ := exec_inv h
  exact not_holds_of_bigStep_error hmain (isEntryState_entryState hsz gvals contents) hpre
    (frun_sound_error hrun)

/-- A fast run of `main` from a concrete entry state the precondition
    admits that ends in an exit the postcondition rejects refutes
    `Holds`. -/
theorem not_holds_of_exec_post {n gvals contents hs hs' e}
    (hsz : prog.sizesArrayFree = true) (hpre : s.pre (entryState prog gvals contents).toState)
    (h : prog.exec n gvals contents hs = .done (.ok e, hs'))
    (hpost : ¬ s.post (entryState prog gvals contents).toState e.toExit) : ¬ Holds s prog := by
  obtain ⟨proc, hmain, hrun⟩ := exec_inv h
  exact not_holds_of_bigStep_post hmain (isEntryState_entryState hsz gvals contents) hpre
    (frun_sound_ok hrun) hpost

/-- `not_holds_of_runRefutes` for the fast run of `main` from a concrete
    entry state.  (The fast interpreter computes in compiled code only:
    the kernel cannot reduce `Std.HashMap`, so `h` is established by
    evaluation, e.g. `native_decide`, or the run is replayed with `run`.) -/
theorem not_holds_of_exec_refutes {n gvals contents hs} {bad : Exit → Bool}
    (hsz : prog.sizesArrayFree = true) (hpre : s.pre (entryState prog gvals contents).toState)
    (hbad : ∀ e, bad e = true → ¬ s.post (entryState prog gvals contents).toState e)
    (h : runRefutes (prog.exec n gvals contents hs) (fun e => bad e.toExit) = true) :
    ¬ Holds s prog := by
  unfold runRefutes at h
  split at h
  · exact not_holds_of_exec_error hsz hpre ‹_›
  · exact not_holds_of_exec_post hsz hpre ‹_› (hbad _ h)
  · cases h

end Refute

/-! ## Refuting `ProcHolds` with the fast interpreter -/

section RefuteProc

variable {s : Contract} {F : ProcTable} {p : PName} {proc : Proc} {γ : GlobalState}
  {vs : List Int}

private theorem execProc_inv {procs : List (PName × Proc)} {g : MGlob} {n hs r}
    (h : execProc procs p g vs n hs = .done r) :
    ∃ proc, tableOf procs p = some proc ∧ vs.length = proc.params.length ∧
      frun n (tableOf procs) proc.body ⟨g, fassignParams proc.params vs⟩ hs = .done r := by
  unfold execProc at h
  simp only [fastTable_eq] at h
  split at h
  · cases h
  · rename_i proc hproc
    split at h
    · exact ⟨proc, hproc, ‹_›, h⟩
    · cases h

/-- A fast run of procedure `p` from globals and arguments the
    precondition admits that faults refutes `ProcHolds`. -/
theorem not_procHolds_of_execProc_error {procs : List (PName × Proc)} {g : MGlob} {n hs hs' k}
    (hpre : s.pre (g.toGlob, vs)) (h : execProc procs p g vs n hs = .done (.error k, hs')) :
    ¬ ProcHolds s (tableOf procs) p := by
  obtain ⟨proc, hp, hlen, hrun⟩ := execProc_inv h
  have := frun_sound_error hrun
  rw [← calleeEntry_toState] at this
  exact not_procHolds_of_bigStep_error hp hlen hpre this

/-- A fast run of procedure `p` from globals and arguments the
    precondition admits that ends in an exit the postcondition rejects
    refutes `ProcHolds`. -/
theorem not_procHolds_of_execProc_post {procs : List (PName × Proc)} {g : MGlob} {n hs hs' e}
    (hpre : s.pre (g.toGlob, vs)) (h : execProc procs p g vs n hs = .done (.ok e, hs'))
    (hpost : ¬ s.post (g.toGlob, vs) e.toExit) : ¬ ProcHolds s (tableOf procs) p := by
  obtain ⟨proc, hp, hlen, hrun⟩ := execProc_inv h
  have := frun_sound_ok hrun
  rw [← calleeEntry_toState] at this
  exact not_procHolds_of_bigStep_post hp hlen hpre this hpost

end RefuteProc

end LHL.Interp
