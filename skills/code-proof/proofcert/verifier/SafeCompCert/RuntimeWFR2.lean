/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.EnvBindingR2

/-!
# Runtime well-formedness for the R2 unordered-operand discipline (U4)

Runtime ordering invariant of verifier-accepted programs.  The source property is
`UnorderedR2.ProgramNoUnseqR2`, stated with the *static* binding predicate
`BoundS p f`.  At runtime, every expression or statement belonging to an
activation of `f` with local environment `e` carries the R2 discipline w.r.t.
the *runtime* binding predicate `BoundE ge e` directly (exactly the premises of
the Csem `Evar` rules), so expression-level consumers never see `BoundS` or
`EnvMatches`.  The static predicate is converted once, at
`step_internal_function` (`EnvBindingR2.statementNoUnseqR2_entry`).

Shape of the invariant:

* `FunctionGoodE ge e f`: the whole body of `f` is good under `BoundE ge e`
  (needed by `goto`, which re-enters `f.fnBody`);
* `FunctionEntryGood ge f`: every environment built by
  `step_internal_function` for `f` makes the body good (carried by internal
  `Callstate`s; it is environment-free);
* `ContGood2 ge e k`: the statement/expression frames of `k` above its first
  `Kcall` are good under the current environment `e`; a `Kcall f e' C ty k'`
  frame records the caller's own environment `e'`, with
  `FunctionGoodE ge e' f`, `∀ v, NoUnseqR2 (BoundE ge e') (C (Eval v ty))` and
  `ContGood2 ge e' k'`;
* `StateGood2 ge`: the current activation and its continuation are good.
  A `Callstate` continuation is good under *every* current environment (it is
  always a call continuation: `Kcall` or `Kstop`), so that it can be adopted
  by the activation created at `step_internal_function`.  A `Returnstate`
  continuation is good under *some* environment: it is produced by
  `callCont`, which is not always a call continuation (`callCont (Kdo k) =
  k`), and it is only consumed through a `Kcall` frame, whose goodness does
  not depend on the current environment.
-/

namespace SafeCompCert
namespace RuntimeWFR2

open CompCert
open UnorderedR2

/-- Static R2 goodness of a source function (the per-function content of
`ProgramNoUnseqR2`). -/
def FunctionGood2 (p : CsyntaxProgram) (f : Function) : Prop :=
  StatementNoUnseqR2 (BoundS p f) f.fnBody

/-- The body of `f` obeys the R2 discipline in the activation environment
`e`. -/
def FunctionGoodE (ge : CGenv) (e : CEnv) (f : Function) : Prop :=
  StatementNoUnseqR2 (BoundE ge e) f.fnBody

/-- Every activation environment that `step_internal_function` can build for
`f` makes the body of `f` good. -/
def FunctionEntryGood (ge : CGenv) (f : Function) : Prop :=
  ∀ (e : CEnv) (m m' : Mem),
    ListNorepet (varNames f.fnParams ++ varNames f.fnVars) →
    AllocVariables ge emptyEnv m (f.fnParams ++ f.fnVars) e m' →
    FunctionGoodE ge e f

/-- Suspended syntax of a continuation, relative to the environment `e` of the
activation owning its top frames. -/
def ContGood2 (ge : CGenv) : CEnv → Cont → Prop
  | _, .Kstop => True
  | e, .Kdo k => ContGood2 ge e k
  | e, .Kseq statement k =>
      StatementNoUnseqR2 (BoundE ge e) statement ∧ ContGood2 ge e k
  | e, .Kifthenelse yes no k =>
      StatementNoUnseqR2 (BoundE ge e) yes ∧
        StatementNoUnseqR2 (BoundE ge e) no ∧ ContGood2 ge e k
  | e, .Kwhile1 condition body k | e, .Kwhile2 condition body k
  | e, .Kdowhile1 condition body k | e, .Kdowhile2 condition body k =>
      NoUnseqR2 (BoundE ge e) condition ∧
        StatementNoUnseqR2 (BoundE ge e) body ∧ ContGood2 ge e k
  | e, .Kfor2 condition increment body k
  | e, .Kfor3 condition increment body k
  | e, .Kfor4 condition increment body k =>
      NoUnseqR2 (BoundE ge e) condition ∧
        StatementNoUnseqR2 (BoundE ge e) increment ∧
        StatementNoUnseqR2 (BoundE ge e) body ∧ ContGood2 ge e k
  | e, .Kswitch1 cases k =>
      LabeledNoUnseqR2 (BoundE ge e) cases ∧ ContGood2 ge e k
  | e, .Kswitch2 k | e, .Kreturn k => ContGood2 ge e k
  | _, .Kcall function e' context ty k =>
      FunctionGoodE ge e' function ∧
        (∀ value, NoUnseqR2 (BoundE ge e') (context (.Eval value ty))) ∧
        ContGood2 ge e' k

/-- Runtime states whose active and suspended syntax obey the R2 discipline
w.r.t. the runtime binding of their own activation.  `Stuckstate` is
excluded. -/
def StateGood2 (ge : CGenv) : CState → Prop
  | .State function statement k e _ =>
      FunctionGoodE ge e function ∧ StatementNoUnseqR2 (BoundE ge e) statement ∧
        ContGood2 ge e k
  | .ExprState function expression k e _ =>
      FunctionGoodE ge e function ∧ NoUnseqR2 (BoundE ge e) expression ∧
        ContGood2 ge e k
  | .Callstate (.Internal function) _ k _ =>
      FunctionEntryGood ge function ∧ ∀ e, ContGood2 ge e k
  | .Callstate (.External _ _ _ _) _ k _ => ∀ e, ContGood2 ge e k
  | .Returnstate _ k _ => ∃ e, ContGood2 ge e k
  | .Stuckstate => False

/-! ## Continuation lemmas -/

/-- Popping statement frames up to the enclosing call preserves goodness.
(Not necessarily a call continuation: `callCont (Kdo k) = k`, as in
CompCert.) -/
theorem contGood2_callCont {ge : CGenv} {e : CEnv} {k : Cont} (h : ContGood2 ge e k) :
    ContGood2 ge e (callCont k) := by
  induction k <;> simp_all [ContGood2, callCont]

/-- A call continuation is good independently of the current environment. -/
theorem contGood2_of_isCallCont {ge : CGenv} {e : CEnv} {k : Cont}
    (h : ContGood2 ge e k) (hk : isCallCont k = true) (e' : CEnv) : ContGood2 ge e' k := by
  cases k <;> simp_all [ContGood2, isCallCont]

/-- A return through a good call frame restores a good caller expression. -/
theorem stateGood2_afterReturn {ge : CGenv} {e₀ : CEnv}
    {value : Val} {function : Function} {environment : CEnv}
    {context : Expr → Expr} {ty : CType} {k : Cont} {memory : Mem}
    (h : ContGood2 ge e₀ (.Kcall function environment context ty k)) :
    StateGood2 ge (.ExprState function (context (.Eval value ty)) k environment memory) :=
  ⟨h.1, h.2.1 value, h.2.2⟩

/-! ## Switch selection -/

section Control

variable {B : BoundPred}

theorem selectSwitchDefault_good2 {cases : LabeledStatements}
    (h : LabeledNoUnseqR2 B cases) : LabeledNoUnseqR2 B (selectSwitchDefault cases) := by
  fun_induction selectSwitchDefault cases <;> simp_all [LabeledNoUnseqR2]

theorem selectSwitchCase_good2 {selector : Int} {cases selected : LabeledStatements}
    (h : LabeledNoUnseqR2 B cases)
    (hselect : selectSwitchCase selector cases = some selected) :
    LabeledNoUnseqR2 B selected := by
  fun_induction selectSwitchCase selector cases <;> simp_all [LabeledNoUnseqR2]
  case case3 =>
    subst selected
    exact h

theorem selectSwitch_good2 {selector : Int} {cases : LabeledStatements}
    (h : LabeledNoUnseqR2 B cases) : LabeledNoUnseqR2 B (selectSwitch selector cases) := by
  unfold selectSwitch
  cases hselect : selectSwitchCase selector cases with
  | none => exact selectSwitchDefault_good2 h
  | some selected => exact selectSwitchCase_good2 h hselect

theorem seqOfLabeledStatement_good2 {cases : LabeledStatements}
    (h : LabeledNoUnseqR2 B cases) : StatementNoUnseqR2 B (seqOfLabeledStatement cases) := by
  fun_induction seqOfLabeledStatement cases <;>
    simp_all [StatementNoUnseqR2, LabeledNoUnseqR2]

theorem selectedSwitchStatement_good2 {selector : Int} {cases : LabeledStatements}
    (h : LabeledNoUnseqR2 B cases) :
    StatementNoUnseqR2 B (seqOfLabeledStatement (selectSwitch selector cases)) :=
  seqOfLabeledStatement_good2 (selectSwitch_good2 h)

end Control

/-! ## Label lookup -/

mutual

/-- Looking up a label in a good statement returns a good statement and only
pushes good suspended syntax (in the same activation) onto the continuation. -/
theorem findLabel_good2 {ge : CGenv} {e : CEnv} {label : Label}
    {statement found : Statement} {k foundK : Cont}
    (hstatement : StatementNoUnseqR2 (BoundE ge e) statement)
    (hk : ContGood2 ge e k)
    (hfind : findLabel label statement k = some (found, foundK)) :
    StatementNoUnseqR2 (BoundE ge e) found ∧ ContGood2 ge e foundK := by
  cases statement with
  | Sskip | Sdo | Sbreak | Scontinue | Sreturn | Sgoto =>
      simp [findLabel] at hfind
  | Ssequence first second =>
      simp only [StatementNoUnseqR2] at hstatement
      simp only [findLabel] at hfind
      cases hfirst : findLabel label first (.Kseq second k) with
      | some firstResult =>
          rw [hfirst] at hfind
          cases firstResult with
          | mk firstFound firstK =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hfind
              obtain ⟨rfl, rfl⟩ := hfind
              exact findLabel_good2 (k := .Kseq second k) hstatement.1 ⟨hstatement.2, hk⟩ hfirst
      | none =>
          rw [hfirst] at hfind
          exact findLabel_good2 hstatement.2 hk hfind
  | Sifthenelse condition yes no =>
      simp only [StatementNoUnseqR2] at hstatement
      simp only [findLabel] at hfind
      cases hyes : findLabel label yes k with
      | some yesResult =>
          rw [hyes] at hfind
          cases yesResult with
          | mk yesFound yesK =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hfind
              obtain ⟨rfl, rfl⟩ := hfind
              exact findLabel_good2 hstatement.2.1 hk hyes
      | none =>
          rw [hyes] at hfind
          exact findLabel_good2 hstatement.2.2 hk hfind
  | Swhile condition body =>
      exact findLabel_good2 (k := .Kwhile2 condition body k) hstatement.2
        ⟨hstatement.1, hstatement.2, hk⟩ hfind
  | Sdowhile condition body =>
      exact findLabel_good2 (k := .Kdowhile1 condition body k) hstatement.2
        ⟨hstatement.1, hstatement.2, hk⟩ hfind
  | Sfor init condition increment body =>
      simp only [StatementNoUnseqR2] at hstatement
      simp only [findLabel] at hfind
      cases hinit : findLabel label init
          (.Kseq (.Sfor .Sskip condition increment body) k) with
      | some initResult =>
          rw [hinit] at hfind
          cases initResult with
          | mk initFound initK =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hfind
              obtain ⟨rfl, rfl⟩ := hfind
              have hfor : StatementNoUnseqR2 (BoundE ge e)
                  (.Sfor .Sskip condition increment body) := by
                simpa [StatementNoUnseqR2] using hstatement.2
              exact findLabel_good2 (k := .Kseq (.Sfor .Sskip condition increment body) k)
                hstatement.1 ⟨hfor, hk⟩ hinit
      | none =>
          rw [hinit] at hfind
          cases hbody : findLabel label body (.Kfor3 condition increment body k) with
          | some bodyResult =>
              rw [hbody] at hfind
              cases bodyResult with
              | mk bodyFound bodyK =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hfind
                  obtain ⟨rfl, rfl⟩ := hfind
                  exact findLabel_good2 (k := .Kfor3 condition increment body k)
                    hstatement.2.2.2 ⟨hstatement.2.1, hstatement.2.2.1, hstatement.2.2.2, hk⟩ hbody
          | none =>
              rw [hbody] at hfind
              exact findLabel_good2 (k := .Kfor4 condition increment body k)
                hstatement.2.2.1
                ⟨hstatement.2.1, hstatement.2.2.1, hstatement.2.2.2, hk⟩ hfind
  | Sswitch selector cases =>
      exact findLabelLs_good2 (k := .Kswitch2 k) hstatement.2 hk hfind
  | Slabel current body =>
      simp only [findLabel] at hfind
      split at hfind
      · cases hfind
        exact ⟨hstatement, hk⟩
      · exact findLabel_good2 (statement := body) hstatement hk hfind

/-- Labeled-statement counterpart of `findLabel_good2`. -/
theorem findLabelLs_good2 {ge : CGenv} {e : CEnv} {label : Label}
    {cases : LabeledStatements} {found : Statement} {k foundK : Cont}
    (hcases : LabeledNoUnseqR2 (BoundE ge e) cases)
    (hk : ContGood2 ge e k)
    (hfind : findLabelLs label cases k = some (found, foundK)) :
    StatementNoUnseqR2 (BoundE ge e) found ∧ ContGood2 ge e foundK := by
  cases cases with
  | LSnil => simp [findLabelLs] at hfind
  | LScons tag statement rest =>
      simp only [LabeledNoUnseqR2] at hcases
      simp only [findLabelLs] at hfind
      cases hstatement : findLabel label statement
          (.Kseq (seqOfLabeledStatement rest) k) with
      | some statementResult =>
          rw [hstatement] at hfind
          cases statementResult with
          | mk statementFound statementK =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hfind
              obtain ⟨rfl, rfl⟩ := hfind
              exact findLabel_good2 (k := .Kseq (seqOfLabeledStatement rest) k) hcases.1
                ⟨seqOfLabeledStatement_good2 hcases.2, hk⟩ hstatement
      | none =>
          rw [hstatement] at hfind
          exact findLabelLs_good2 hcases.2 hk hfind

end

/-! ## Function provenance -/

/-- Environment-side obligation: every internal function reachable by a
function value is entry-good. -/
def InternalFunctionsGood2 (ge : CGenv) : Prop :=
  ∀ {value : Val} {function : Function},
    Genv.findFunct ge.genvGenv value = some (.Internal function) →
      FunctionEntryGood ge function

/-- Static goodness plus positivity of statically bound names gives
entry-goodness in `globalenvC p` (the R2 conversion at function entry). -/
theorem functionEntryGood_of_functionGood2 {p : CsyntaxProgram} {f : Function}
    (hpos : EnvBindingR2.BoundSPos p f) (h : FunctionGood2 p f) :
    FunctionEntryGood (globalenvC p) f :=
  fun _ _ _ hnr ha => EnvBindingR2.statementNoUnseqR2_entry hpos hnr ha h

/-- Program-level combination of `ProgramNoUnseqR2` and positivity. -/
def ProgramGood2 (p : CsyntaxProgram) : Prop :=
  ∀ id f, (id, Globdef.Gfun (CFundef.Internal f)) ∈ p.progDefs →
    FunctionEntryGood (globalenvC p) f

theorem programGood2_of_programNoUnseqR2 {p : CsyntaxProgram}
    (h : ProgramNoUnseqR2 p) (hpos : EnvBindingR2.ProgramBoundSPos p) : ProgramGood2 p :=
  fun id f hmem => functionEntryGood_of_functionGood2 (hpos id f hmem) (h id f hmem)

private def GlobdefGood2 (ge : CGenv) : Globdef CFundefC CType → Prop
  | .Gfun (.Internal function) => FunctionEntryGood ge function
  | _ => True

private def DefsGood2 (ge : CGenv) (g : Genv CFundefC CType) : Prop :=
  ∀ block definition, Genv.findDef g block = some definition → GlobdefGood2 ge definition

private theorem defsGood2_addGlobals {ge : CGenv} :
    ∀ (definitions : List (Ident × Globdef CFundefC CType)) (g : Genv CFundefC CType),
      1 ≤ g.genvNext → DefsGood2 ge g →
      (∀ named ∈ definitions, GlobdefGood2 ge named.2) →
      DefsGood2 ge (Genv.addGlobals g definitions)
  | [], _, _, hg, _ => hg
  | named :: definitions, g, hnext, hg, hall => by
      change DefsGood2 ge (Genv.addGlobals (Genv.addGlobal g named) definitions)
      refine defsGood2_addGlobals definitions (Genv.addGlobal g named)
        (by simp [Genv.addGlobal]) ?_ (fun later hm => hall later (by simp [hm]))
      intro block definition hfind
      unfold Genv.findDef Genv.addGlobal at hfind
      by_cases heq : block = g.genvNext
      · subst block
        rw [PTree.get_set_same hnext] at hfind
        cases hfind
        exact hall named (by simp)
      · rw [PTree.get_set_ne heq] at hfind
        exact hg block definition hfind

private theorem globalenv_defsGood2 {p : CsyntaxProgram} (h : ProgramGood2 p) :
    DefsGood2 (globalenvC p) (Genv.globalenv p.toProgram) := by
  apply defsGood2_addGlobals p.progDefs (Genv.emptyGenv p.progPublic)
    (by simp [Genv.emptyGenv])
  · intro block definition hfind
    simp [Genv.findDef, Genv.emptyGenv, PTree.empty, PTree.get] at hfind
  · intro named hmember
    rcases named with ⟨id, definition⟩
    cases definition with
    | Gvar gv => trivial
    | Gfun fundef =>
        cases fundef with
        | External ef args result callingConvention => trivial
        | Internal fn => exact h id fn hmember

/-- Block-based lookup of an internal function in a good program. -/
theorem functionEntryGood_of_findFunctPtr {p : CsyntaxProgram} (h : ProgramGood2 p)
    {block : Block} {function : Function}
    (hfind : Genv.findFunctPtr (globalenvC p).genvGenv block = some (.Internal function)) :
    FunctionEntryGood (globalenvC p) function := by
  unfold Genv.findFunctPtr at hfind
  cases hdefinition : Genv.findDef (globalenvC p).genvGenv block with
  | none => simp [hdefinition] at hfind
  | some definition =>
      cases definition with
      | Gvar gv => simp [hdefinition] at hfind
      | Gfun fundef =>
          simp [hdefinition] at hfind
          subst fundef
          exact globalenv_defsGood2 h block (.Gfun (.Internal function)) hdefinition

/-- Value-based lookup (the form used by `Callred`). -/
theorem internalFunctionsGood2_of_programGood2 {p : CsyntaxProgram} (h : ProgramGood2 p) :
    InternalFunctionsGood2 (globalenvC p) := by
  intro value function hfind
  cases value <;> simp [Genv.findFunct] at hfind
  exact functionEntryGood_of_findFunctPtr h hfind.2

end RuntimeWFR2
end SafeCompCert
