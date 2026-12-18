/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.VerifierWFProofs
import CompCert.Cfrontend.CsemRel

/-!
# Runtime non-volatility invariant

The source-level property from `VerifierWFProofs` is extended to suspended
statements and expression contexts stored in C continuations.
-/

namespace SafeCompCert
namespace RuntimeNonvolatile

open CompCert
open VerifierWFProofs

def FunctionNonvolatile (function : Function) : Prop :=
  NonvolatileStatement function.fnBody

def ContNonvolatile : Cont → Prop
  | .Kstop => True
  | .Kdo k => ContNonvolatile k
  | .Kseq statement k =>
      NonvolatileStatement statement ∧ ContNonvolatile k
  | .Kifthenelse yes no k =>
      NonvolatileStatement yes ∧ NonvolatileStatement no ∧ ContNonvolatile k
  | .Kwhile1 condition body k | .Kwhile2 condition body k
  | .Kdowhile1 condition body k | .Kdowhile2 condition body k =>
      NonvolatileExpr condition ∧ NonvolatileStatement body ∧ ContNonvolatile k
  | .Kfor2 condition increment body k
  | .Kfor3 condition increment body k
  | .Kfor4 condition increment body k =>
      NonvolatileExpr condition ∧ NonvolatileStatement increment ∧
        NonvolatileStatement body ∧ ContNonvolatile k
  | .Kswitch1 cases k =>
      NonvolatileLabeledStatements cases ∧ ContNonvolatile k
  | .Kswitch2 k | .Kreturn k => ContNonvolatile k
  | .Kcall function _ context ty k =>
      FunctionNonvolatile function ∧
        (∀ value, NonvolatileExpr (context (.Eval value ty))) ∧
        ContNonvolatile k

def StateNonvolatile : CState → Prop
  | .State function statement k _ _ =>
      FunctionNonvolatile function ∧ NonvolatileStatement statement ∧
        ContNonvolatile k
  | .ExprState function expression k _ _ =>
      FunctionNonvolatile function ∧ NonvolatileExpr expression ∧
        ContNonvolatile k
  | .Callstate (.Internal function) _ k _ =>
      FunctionNonvolatile function ∧ ContNonvolatile k
  | .Callstate (.External _ _ _ _) _ k _ => ContNonvolatile k
  | .Returnstate _ k _ => ContNonvolatile k
  | .Stuckstate => False

theorem StateNonvolatile.notStuck {state : CState}
    (h : StateNonvolatile state) : state ≠ .Stuckstate := by
  intro heq
  subst state
  exact h

theorem functionNonvolatile_of_program
    {program : CsyntaxProgram} (hprogram : ProgramNonvolatile program)
    {id : Ident} {function : Function}
    (hmember : (id, Globdef.Gfun (CFundef.Internal function)) ∈ program.progDefs) :
    FunctionNonvolatile function :=
  hprogram id function hmember

theorem contNonvolatile_callCont {k : Cont} (h : ContNonvolatile k) :
    ContNonvolatile (callCont k) := by
  induction k <;> simp_all [ContNonvolatile, callCont]

theorem statementNonvolatile_seqOfLabeledStatement
    {cases : LabeledStatements} (h : NonvolatileLabeledStatements cases) :
    NonvolatileStatement (seqOfLabeledStatement cases) := by
  fun_induction seqOfLabeledStatement cases <;>
    simp_all [NonvolatileLabeledStatements, NonvolatileStatement]

theorem stateNonvolatile_afterReturn
    {value : Val} {function : Function} {environment : CEnv}
    {context : Expr → Expr} {ty : CType} {k : Cont} {memory : Mem}
    (h : ContNonvolatile (.Kcall function environment context ty k)) :
    StateNonvolatile
      (.ExprState function (context (.Eval value ty)) k environment memory) := by
  simpa [ContNonvolatile, StateNonvolatile, FunctionNonvolatile] using
    And.intro h.1 (And.intro (h.2.1 value) h.2.2)

/-! ## Control-flow syntax -/

theorem selectSwitchDefault_nonvolatile {cases : LabeledStatements}
    (h : NonvolatileLabeledStatements cases) :
    NonvolatileLabeledStatements (selectSwitchDefault cases) := by
  fun_induction selectSwitchDefault cases <;>
    simp_all [NonvolatileLabeledStatements]

theorem selectSwitchCase_nonvolatile
    {selector : Int} {cases selected : LabeledStatements}
    (h : NonvolatileLabeledStatements cases)
    (hselect : selectSwitchCase selector cases = some selected) :
    NonvolatileLabeledStatements selected := by
  fun_induction selectSwitchCase selector cases <;>
    simp_all [NonvolatileLabeledStatements]
  case case3 =>
    subst selected
    exact h

theorem selectSwitch_nonvolatile {selector : Int} {cases : LabeledStatements}
    (h : NonvolatileLabeledStatements cases) :
    NonvolatileLabeledStatements (selectSwitch selector cases) := by
  unfold selectSwitch
  cases hselect : selectSwitchCase selector cases with
  | none => exact selectSwitchDefault_nonvolatile h
  | some selected => exact selectSwitchCase_nonvolatile h hselect

theorem selectedSwitchStatement_nonvolatile
    {selector : Int} {cases : LabeledStatements}
    (h : NonvolatileLabeledStatements cases) :
    NonvolatileStatement
      (seqOfLabeledStatement (selectSwitch selector cases)) :=
  statementNonvolatile_seqOfLabeledStatement (selectSwitch_nonvolatile h)

mutual

theorem findLabel_nonvolatile {label : Label} {statement found : Statement}
    {k foundK : Cont}
    (hstatement : NonvolatileStatement statement)
    (hk : ContNonvolatile k)
    (hfind : findLabel label statement k = some (found, foundK)) :
    NonvolatileStatement found ∧ ContNonvolatile foundK := by
  cases statement with
  | Sskip | Sdo | Sbreak | Scontinue | Sreturn | Sgoto =>
      simp [findLabel] at hfind
  | Ssequence first second =>
      simp only [NonvolatileStatement] at hstatement
      simp only [findLabel] at hfind
      cases hfirst : findLabel label first (.Kseq second k) with
      | some result =>
          rw [hfirst] at hfind
          rcases result with ⟨firstFound, firstK⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hfind
          obtain ⟨rfl, rfl⟩ := hfind
          exact findLabel_nonvolatile hstatement.1
            (by simpa [ContNonvolatile] using And.intro hstatement.2 hk) hfirst
      | none =>
          rw [hfirst] at hfind
          exact findLabel_nonvolatile hstatement.2 hk hfind
  | Sifthenelse condition yes no =>
      simp only [NonvolatileStatement] at hstatement
      simp only [findLabel] at hfind
      cases hyes : findLabel label yes k with
      | some result =>
          rw [hyes] at hfind
          rcases result with ⟨yesFound, yesK⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hfind
          obtain ⟨rfl, rfl⟩ := hfind
          exact findLabel_nonvolatile hstatement.2.1 hk hyes
      | none =>
          rw [hyes] at hfind
          exact findLabel_nonvolatile hstatement.2.2 hk hfind
  | Swhile condition body =>
      exact findLabel_nonvolatile hstatement.2
        (by simpa [ContNonvolatile] using
          And.intro hstatement.1 (And.intro hstatement.2 hk)) hfind
  | Sdowhile condition body =>
      exact findLabel_nonvolatile hstatement.2
        (by simpa [ContNonvolatile] using
          And.intro hstatement.1 (And.intro hstatement.2 hk)) hfind
  | Sfor init condition increment body =>
      simp only [NonvolatileStatement] at hstatement
      simp only [findLabel] at hfind
      cases hinit : findLabel label init
          (.Kseq (.Sfor .Sskip condition increment body) k) with
      | some result =>
          rw [hinit] at hfind
          rcases result with ⟨initFound, initK⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hfind
          obtain ⟨rfl, rfl⟩ := hfind
          have hfor : NonvolatileStatement
              (.Sfor .Sskip condition increment body) := by
            simpa [NonvolatileStatement] using hstatement.2
          exact findLabel_nonvolatile hstatement.1
            (by simpa [ContNonvolatile] using And.intro hfor hk) hinit
      | none =>
          rw [hinit] at hfind
          cases hbody : findLabel label body
              (.Kfor3 condition increment body k) with
          | some result =>
              rw [hbody] at hfind
              rcases result with ⟨bodyFound, bodyK⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hfind
              obtain ⟨rfl, rfl⟩ := hfind
              exact findLabel_nonvolatile hstatement.2.2.2
                (by simpa [ContNonvolatile] using
                  ⟨hstatement.2.1, hstatement.2.2.1,
                    hstatement.2.2.2, hk⟩) hbody
          | none =>
              rw [hbody] at hfind
              exact findLabel_nonvolatile hstatement.2.2.1
                (by simpa [ContNonvolatile] using
                  ⟨hstatement.2.1, hstatement.2.2.1,
                    hstatement.2.2.2, hk⟩) hfind
  | Sswitch selector cases =>
      exact findLabelLs_nonvolatile hstatement.2
        (by simpa [ContNonvolatile] using hk) hfind
  | Slabel current body =>
      simp only [findLabel] at hfind
      split at hfind
      · cases hfind
        exact ⟨hstatement, hk⟩
      · exact findLabel_nonvolatile (statement := body) hstatement hk hfind

theorem findLabelLs_nonvolatile {label : Label} {cases : LabeledStatements}
    {found : Statement} {k foundK : Cont}
    (hcases : NonvolatileLabeledStatements cases)
    (hk : ContNonvolatile k)
    (hfind : findLabelLs label cases k = some (found, foundK)) :
    NonvolatileStatement found ∧ ContNonvolatile foundK := by
  cases cases with
  | LSnil => simp [findLabelLs] at hfind
  | LScons tag statement rest =>
      simp only [NonvolatileLabeledStatements] at hcases
      simp only [findLabelLs] at hfind
      cases hstatement : findLabel label statement
          (.Kseq (seqOfLabeledStatement rest) k) with
      | some result =>
          rw [hstatement] at hfind
          rcases result with ⟨statementFound, statementK⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hfind
          obtain ⟨rfl, rfl⟩ := hfind
          exact findLabel_nonvolatile hcases.1
            (by simpa [ContNonvolatile] using
              And.intro (statementNonvolatile_seqOfLabeledStatement hcases.2) hk)
            hstatement
      | none =>
          rw [hstatement] at hfind
          exact findLabelLs_nonvolatile hcases.2 hk hfind

end


/-! ## Global provenance and initial states -/

private def GlobdefNonvolatile : Globdef CFundefC CType → Prop
  | .Gfun (.Internal function) => FunctionNonvolatile function
  | _ => True

private def DefsNonvolatile (ge : Genv CFundefC CType) : Prop :=
  ∀ block definition,
    Genv.findDef ge block = some definition → GlobdefNonvolatile definition

private theorem defsNonvolatile_empty (publicIds : List Ident) :
    DefsNonvolatile (Genv.emptyGenv publicIds) := by
  intro block definition hfind
  simp [Genv.findDef, Genv.emptyGenv, PTree.empty, PTree.get] at hfind

private theorem defsNonvolatile_addGlobal
    {ge : Genv CFundefC CType} (hnext : 1 ≤ ge.genvNext)
    (hge : DefsNonvolatile ge) {named : Ident × Globdef CFundefC CType}
    (hnamed : GlobdefNonvolatile named.2) :
    DefsNonvolatile (Genv.addGlobal ge named) := by
  intro block definition hfind
  unfold Genv.findDef Genv.addGlobal at hfind
  by_cases heq : block = ge.genvNext
  · subst block
    rw [PTree.get_set_same hnext] at hfind
    cases hfind
    exact hnamed
  · rw [PTree.get_set_ne heq] at hfind
    exact hge block definition hfind

private theorem defsNonvolatile_addGlobals :
    ∀ (definitions : List (Ident × Globdef CFundefC CType))
      (ge : Genv CFundefC CType),
      1 ≤ ge.genvNext → DefsNonvolatile ge →
      (∀ named ∈ definitions, GlobdefNonvolatile named.2) →
      DefsNonvolatile (Genv.addGlobals ge definitions)
  | [], _, _, hge, _ => hge
  | named :: definitions, ge, hnext, hge, hall => by
      change DefsNonvolatile (Genv.addGlobals (Genv.addGlobal ge named) definitions)
      exact defsNonvolatile_addGlobals definitions (Genv.addGlobal ge named)
        (by simp [Genv.addGlobal])
        (defsNonvolatile_addGlobal hnext hge (hall named (by simp)))
        (fun later hmember => hall later (by simp [hmember]))

private theorem globalenv_defsNonvolatile
    {program : CsyntaxProgram} (hprogram : ProgramNonvolatile program) :
    DefsNonvolatile (Genv.globalenv program.toProgram) := by
  apply defsNonvolatile_addGlobals program.progDefs
    (Genv.emptyGenv program.progPublic)
    (by simp [Genv.emptyGenv])
    (defsNonvolatile_empty program.progPublic)
  intro named hmember
  rcases named with ⟨id, definition⟩
  cases definition with
  | Gvar => trivial
  | Gfun fundef =>
      cases fundef with
      | External => trivial
      | Internal function => exact functionNonvolatile_of_program hprogram hmember

theorem functionNonvolatile_of_findFunctPtr
    {program : CsyntaxProgram} (hprogram : ProgramNonvolatile program)
    {block : Block} {function : Function}
    (hfind : Genv.findFunctPtr (globalenvC program).genvGenv block =
      some (.Internal function)) : FunctionNonvolatile function := by
  unfold Genv.findFunctPtr at hfind
  cases hdefinition : Genv.findDef (globalenvC program).genvGenv block with
  | none => simp [hdefinition] at hfind
  | some definition =>
      cases definition with
      | Gvar => simp [hdefinition] at hfind
      | Gfun fundef =>
          simp [hdefinition] at hfind
          subst fundef
          exact globalenv_defsNonvolatile hprogram block
            (.Gfun (.Internal function)) hdefinition

theorem functionNonvolatile_of_findFunct
    {program : CsyntaxProgram} (hprogram : ProgramNonvolatile program)
    {value : Val} {function : Function}
    (hfind : Genv.findFunct (globalenvC program).genvGenv value =
      some (.Internal function)) : FunctionNonvolatile function := by
  cases value <;> simp [Genv.findFunct] at hfind
  rename_i block offset
  exact functionNonvolatile_of_findFunctPtr hprogram hfind.2

theorem initialState_nonvolatile
    {program : CsyntaxProgram} {state : CState}
    (hprogram : ProgramNonvolatile program)
    (hinitial : InitialState program state) : StateNonvolatile state := by
  cases hinitial with
  | initial_state_intro block fundef memory hmemory hsymbol hfind htype =>
      cases fundef with
      | Internal function =>
          exact ⟨functionNonvolatile_of_findFunctPtr hprogram hfind, trivial⟩
      | External => trivial

/-! ## Shared statement steps -/

def InternalFunctionsNonvolatile (ge : CGenv) : Prop :=
  ∀ {value : Val} {function : Function},
    Genv.findFunct ge.genvGenv value = some (.Internal function) →
      FunctionNonvolatile function

theorem internalFunctionsNonvolatile_globalenv
    {program : CsyntaxProgram} (hprogram : ProgramNonvolatile program) :
    InternalFunctionsNonvolatile (globalenvC program) := by
  intro value function hfind
  exact functionNonvolatile_of_findFunct hprogram hfind

/-- Statement/control steps are common to Csem and Cstrategy and preserve the
runtime non-volatility invariant. -/
theorem sstep_preserves
    {S : ExtSpec} {ge : CGenv} {source target : CState} {trace : Trace}
    (_hfunctions : InternalFunctionsNonvolatile ge)
    (hstep : Sstep S ge source trace target)
    (hsource : StateNonvolatile source) : StateNonvolatile target := by
  cases hstep <;>
    simp_all [StateNonvolatile, ContNonvolatile, FunctionNonvolatile,
      NonvolatileStatement]
  case step_ifthenelse_2 =>
    split
    · exact hsource.2.2.1
    · exact hsource.2.2.2.1
  case step_return_0 =>
    exact contNonvolatile_callCont hsource.2
  case step_return_2 =>
    exact contNonvolatile_callCont hsource.2.2
  case step_expr_switch =>
    exact selectedSwitchStatement_nonvolatile hsource.2.2.1
  case step_goto =>
    apply findLabel_nonvolatile hsource.1
      (contNonvolatile_callCont hsource.2)
    assumption

end RuntimeNonvolatile
end SafeCompCert
