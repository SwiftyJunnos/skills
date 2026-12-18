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
  The effective well-formedness checker for concurrent programs,
  verified against `WfCProgram` (`LHLConc/Wf.lean`).

  `checkCProgram P = true ↔ WfCProgram P`, so well-formedness of a
  concrete program is discharged by `decide`.  It runs the release's
  sequential checker (`LHL/WfCheck.lean`: `wfCmdB`, `wfProcB`, over
  the same indexed name sets) on basic commands, atomic bodies and
  procedures,
  and adds one pass over the concurrent structure.
-/
import LHL.WfCheck
import LHLConc.Wf

namespace LHL.Conc

open LHL

def wfCCmdB (GV GA : NameSet) (PM : ProcMap) (LV : NameSet) : CCmd → Bool
  | .basic c => wfCmdB GV GA PM LV c.toCmd
  | .seq c₁ c₂ => wfCCmdB GV GA PM LV c₁ && wfCCmdB GV GA PM LV c₂
  | .ite b c₁ c₂ =>
      wfBExprB LV GV GA b && wfCCmdB GV GA PM LV c₁ && wfCCmdB GV GA PM LV c₂
  | .whileDo b c => wfBExprB LV GV GA b && wfCCmdB GV GA PM LV c
  | .par c₁ c₂ => wfCCmdB GV GA PM LV c₁ && wfCCmdB GV GA PM LV c₂
  | .atomic c => wfCmdB GV GA PM LV c
  | .await b c => wfBExprB LV GV GA b && wfCmdB GV GA PM LV c

/-- The checker: build the sequential index once, then check. -/
def checkCProgram (P : CProgram) : Bool :=
  let GV := gvarSet P.ints
  let GA := gavarSet (arrNames P.toProgram)
  let PM := procMap P.procs
  nodupB (P.ints.map GVar.name) ∅ &&
  nodupB ((arrNames P.toProgram).map GAVar.name) ∅ &&
  nodupB ((P.procs.map Prod.fst).map PName.name) ∅ &&
  nodupB (P.locals.map Var.name) ∅ &&
  P.arrays.all (fun p => wfExprB (varSet []) GV (gavarSet []) p.2 && totalExprB p.2) &&
  P.procs.all (fun p => wfProcB GV GA PM p.2) &&
  wfCCmdB GV GA PM (varSet P.locals) P.main

theorem wfCCmdB_correct (prog : Program) (LV : List Var) :
    ∀ c, wfCCmdB (gvarSet prog.ints) (gavarSet (arrNames prog))
        (procMap prog.procs) (varSet LV) c = true ↔ WfCCmd prog LV c := by
  intro c
  induction c with
  | basic c =>
      simp only [wfCCmdB, wfCmdB_correct]
      exact ⟨WfCCmd.basic, fun h => by cases h; assumption⟩
  | seq c₁ c₂ ih₁ ih₂ =>
      simp only [wfCCmdB, Bool.and_eq_true, ih₁, ih₂]
      exact ⟨fun h => .seq h.1 h.2, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
  | ite b c₁ c₂ ih₁ ih₂ =>
      simp only [wfCCmdB, Bool.and_eq_true, ih₁, ih₂, wfBExprB_correct]
      exact ⟨fun h => .ite h.1.1 h.1.2 h.2, fun h => by cases h; exact ⟨⟨‹_›, ‹_›⟩, ‹_›⟩⟩
  | whileDo b c ih =>
      simp only [wfCCmdB, Bool.and_eq_true, ih, wfBExprB_correct]
      exact ⟨fun h => .whileDo h.1 h.2, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
  | par c₁ c₂ ih₁ ih₂ =>
      simp only [wfCCmdB, Bool.and_eq_true, ih₁, ih₂]
      exact ⟨fun h => .par h.1 h.2, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
  | atomic c =>
      simp only [wfCCmdB, wfCmdB_correct]
      exact ⟨WfCCmd.atomic, fun h => by cases h; assumption⟩
  | await b c =>
      simp only [wfCCmdB, Bool.and_eq_true, wfCmdB_correct, wfBExprB_correct]
      exact ⟨fun h => .await h.1 h.2, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩

theorem checkCProgram_correct (P : CProgram) : checkCProgram P = true ↔ WfCProgram P := by
  have hSizes :
      (P.arrays.all (fun p => wfExprB (varSet []) (gvarSet P.ints) (gavarSet []) p.2 &&
          totalExprB p.2) = true) ↔
        ∀ ga e, (ga, e) ∈ P.arrays → WfExpr [] P.ints [] e ∧ TotalExpr e := by
    rw [List.all_eq_true]
    constructor
    · intro h ga e hmem
      have hp := h (ga, e) hmem
      simp only [Bool.and_eq_true] at hp
      exact ⟨(wfExprB_correct _ _ _ e).mp hp.1, (totalExprB_correct e).mp hp.2⟩
    · intro h x hx
      obtain ⟨ga, e⟩ := x
      simp only [Bool.and_eq_true]
      obtain ⟨hw, ht⟩ := h ga e hx
      exact ⟨(wfExprB_correct _ _ _ e).mpr hw, (totalExprB_correct e).mpr ht⟩
  have hProcs :
      (P.procs.all (fun p => wfProcB (gvarSet P.toProgram.ints)
          (gavarSet (arrNames P.toProgram)) (procMap P.toProgram.procs) p.2) = true) ↔
        ∀ p proc, (p, proc) ∈ P.procs → WfProc P.toProgram proc := by
    rw [List.all_eq_true]
    constructor
    · intro h p proc hmem
      have hp := h (p, proc) hmem
      simp only [wfProcB, Bool.and_eq_true] at hp
      exact ⟨(nodup_names Var.name_injective _).mp hp.1, (wfCmdB_correct _ _ _).mp hp.2⟩
    · intro h x hx
      obtain ⟨p, proc⟩ := x
      have hw := h p proc hx
      simp only [wfProcB, Bool.and_eq_true]
      exact ⟨(nodup_names Var.name_injective _).mpr hw.1, (wfCmdB_correct _ _ _).mpr hw.2⟩
  have hMain := wfCCmdB_correct P.toProgram P.locals P.main
  show (nodupB (P.ints.map GVar.name) ∅ &&
    nodupB ((arrNames P.toProgram).map GAVar.name) ∅ &&
    nodupB ((P.procs.map Prod.fst).map PName.name) ∅ &&
    nodupB (P.locals.map Var.name) ∅ &&
    P.arrays.all (fun p => wfExprB (varSet []) (gvarSet P.ints) (gavarSet []) p.2 &&
      totalExprB p.2) &&
    P.procs.all (fun p => wfProcB (gvarSet P.toProgram.ints) (gavarSet (arrNames P.toProgram))
      (procMap P.toProgram.procs) p.2) &&
    wfCCmdB (gvarSet P.toProgram.ints) (gavarSet (arrNames P.toProgram))
      (procMap P.toProgram.procs) (varSet P.locals) P.main) = true ↔ _
  simp only [Bool.and_eq_true, hSizes, hProcs, hMain,
    nodup_names GVar.name_injective P.ints,
    nodup_names GAVar.name_injective (arrNames P.toProgram),
    nodup_names PName.name_injective (P.procs.map Prod.fst),
    nodup_names Var.name_injective P.locals]
  constructor
  · intro h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h.ints_nodup, h.arrays_nodup⟩, h.procs_nodup⟩, h.locals_nodup⟩, h.sizes⟩,
      h.procs⟩, h.main⟩

/-- Discharge well-formedness from the checker, e.g.
    `wf_of_checkC (by decide)`. -/
theorem wf_of_checkC {P : CProgram} (h : checkCProgram P = true) : WfCProgram P :=
  (checkCProgram_correct P).mp h

/-- Well-formedness is decidable, through the verified checker:
    `WfCProgram P` for a concrete `P` is proved by `decide`. -/
instance (P : CProgram) : Decidable (WfCProgram P) :=
  decidable_of_decidable_of_iff (checkCProgram_correct P)

end LHL.Conc
