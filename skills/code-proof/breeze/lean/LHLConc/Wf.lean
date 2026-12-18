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
  Well-formedness of concurrent programs (relational).  NOT TRUSTED.

  `CHolds` and `CStep` (`LHLConc/Semantics.lean`) do not depend on it:
  the semantics is total on every program.  As `LHL/Wf.lean` for
  sequential programs, it catches programs that are meaningful but
  probably not what their author meant.  It reuses the sequential
  static semantics for everything sequential: basic commands (as
  `BCmd.toCmd`), atomic bodies and procedures are checked by
  `WfCmd`/`WfProc` against the program's sequential part
  (`CProgram.toProgram`); on an embedded `c.toC` it is `WfCmd` of `c`
  (`WfCCmd.toC_iff`).  `LHLConc/WfCheck.lean`
  decides it (verified), so `by decide` proves it of a concrete program.
-/
import LHL.Wf
import LHLConc.Syntax

namespace LHL.Conc

open LHL

/-- The sequential part of a concurrent program: its globals, arrays and
    procedures.  The `main` name is a placeholder that nothing reads:
    only `WfCmd` and `WfProc` are used on it, never `WfProgram`. -/
def CProgram.toProgram (P : CProgram) : Program where
  ints := P.ints
  arrays := P.arrays
  procs := P.procs
  main := ⟨"main"⟩

/-- Every name a concurrent command reads or writes is in scope (locals
    in `LV`, globals and arrays declared), every call names a declared
    procedure with the right number of arguments. -/
inductive WfCCmd (prog : Program) (LV : List Var) : CCmd → Prop where
  | basic {c : BCmd} : WfCmd prog LV c.toCmd → WfCCmd prog LV (.basic c)
  | seq {c₁ c₂ : CCmd} :
      WfCCmd prog LV c₁ → WfCCmd prog LV c₂ → WfCCmd prog LV (.seq c₁ c₂)
  | ite {b : BExpr} {c₁ c₂ : CCmd} :
      WfBExpr LV prog.ints (arrNames prog) b →
      WfCCmd prog LV c₁ → WfCCmd prog LV c₂ → WfCCmd prog LV (.ite b c₁ c₂)
  | whileDo {b : BExpr} {c : CCmd} :
      WfBExpr LV prog.ints (arrNames prog) b →
      WfCCmd prog LV c → WfCCmd prog LV (.whileDo b c)
  | par {c₁ c₂ : CCmd} :
      WfCCmd prog LV c₁ → WfCCmd prog LV c₂ → WfCCmd prog LV (.par c₁ c₂)
  | atomic {c : Cmd} : WfCmd prog LV c → WfCCmd prog LV (.atomic c)
  | await {b : BExpr} {c : Cmd} :
      WfBExpr LV prog.ints (arrNames prog) b →
      WfCmd prog LV c → WfCCmd prog LV (.await b c)

/-- On the embedding of a sequential command, well-formedness is the
    sequential one. -/
theorem WfCCmd.toC_iff {prog : Program} {LV : List Var} {c : Cmd} :
    WfCCmd prog LV c.toC ↔ WfCmd prog LV c := by
  induction c with
  | seq c₁ c₂ ih₁ ih₂ =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h with | seq h₁ h₂ => exact .seq (ih₁.1 h₁) (ih₂.1 h₂)
      · cases h with | seq h₁ h₂ => exact .seq (ih₁.2 h₁) (ih₂.2 h₂)
  | ite b c₁ c₂ ih₁ ih₂ =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h with | ite hb h₁ h₂ => exact .ite hb (ih₁.1 h₁) (ih₂.1 h₂)
      · cases h with | ite hb h₁ h₂ => exact .ite hb (ih₁.2 h₁) (ih₂.2 h₂)
  | whileDo b c ih =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h with | whileDo hb h => exact .whileDo hb (ih.1 h)
      · cases h with | whileDo hb h => exact .whileDo hb (ih.2 h)
  | _ => exact ⟨fun h => by cases h; assumption, fun h => .basic h⟩

/-- A concurrent program is well-formed when global scalar, array,
    procedure and `main`-local names are each duplicate-free, every
    array size is a total expression over the global scalars, every
    procedure is well-formed, and `main` is in the scope of its locals
    (every thread outside a procedure works on copies of them). -/
structure WfCProgram (P : CProgram) : Prop where
  ints_nodup : P.ints.Nodup
  arrays_nodup : (arrNames P.toProgram).Nodup
  procs_nodup : (P.procs.map Prod.fst).Nodup
  locals_nodup : P.locals.Nodup
  sizes : ∀ ga e, (ga, e) ∈ P.arrays → WfExpr [] P.ints [] e ∧ TotalExpr e
  procs : ∀ p proc, (p, proc) ∈ P.procs → WfProc P.toProgram proc
  main : WfCCmd P.toProgram P.locals P.main

end LHL.Conc
