/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LocalConfluence
import SafeCompCert.NonvolatileCsem

/-!
# Classification of competing Csem expression steps

For verifier-accepted runtime states, independent pure redexes commute and
ordinary head reductions are functional.  The only effective head reduction
whose result may still be chosen non-deterministically is `red_builtin`, where
the choice comes directly from the supplied `ExtSpec`.

The full decomposition of two arbitrary `Context` derivations is kept
separate from this semantic classification.  The results here give its three
nonempty leaves: equality, a silent diamond, or an explicit pair of calls to
the same external builtin relation.
-/

namespace SafeCompCert
namespace EstepClassification

open CompCert
open WfCsemStrategy
open VerifierWFProofs

/-- Two reductions of the same builtin redex, exposing both invocations of
the external relation.  The syntactic external function, argument types,
argument expressions, and result type are shared. -/
inductive ExternalBuiltinFork (S : ExtSpec) (ge : CGenv) (memory : Mem) :
    Expr → Trace → Expr → Mem → Trace → Expr → Mem → Prop where
  | intro (ef : ExternalFunction) (types : List CType) (args : Exprlist)
      (ty : CType) (leftArgs rightArgs : List Val)
      (leftTrace rightTrace : Trace) (leftValue rightValue : Val)
      (leftMemory rightMemory : Mem) :
      CastArguments memory args types leftArgs →
      CastArguments memory args types rightArgs →
      leftArgs = rightArgs →
      externalCall S ef ge leftArgs memory leftTrace leftValue leftMemory →
      externalCall S ef ge rightArgs memory rightTrace rightValue rightMemory →
      ExternalBuiltinFork S ge memory (.Ebuiltin ef types args ty)
        leftTrace (.Eval leftValue ty) leftMemory
        rightTrace (.Eval rightValue ty) rightMemory

/-- Semantic alternatives for two reductions of one rvalue head redex. -/
inductive SameRredClassification (S : ExtSpec) (ge : CGenv) (memory : Mem)
    (redex : Expr) (leftTrace : Trace) (left : Expr) (leftMemory : Mem)
    (rightTrace : Trace) (right : Expr) (rightMemory : Mem) : Prop where
  | equal : leftTrace = rightTrace → left = right → leftMemory = rightMemory →
      SameRredClassification S ge memory redex leftTrace left leftMemory
        rightTrace right rightMemory
  | external : ExternalBuiltinFork S ge memory redex
      leftTrace left leftMemory rightTrace right rightMemory →
      SameRredClassification S ge memory redex leftTrace left leftMemory
        rightTrace right rightMemory

/-- A pair of full `Estep`s is either already joinable or is the same
external-builtin redex under the same expression context. -/
inductive PairClassification (S : ExtSpec) (ge : CGenv) :
    CState → Trace → CState → Trace → CState → Prop where
  | joinable {source left right leftTrace rightTrace} :
      Estep S ge source leftTrace left →
      Estep S ge source rightTrace right →
      left ≠ .Stuckstate → right ≠ .Stuckstate →
      leftTrace = rightTrace → LocalConfluence.EstepJoinable S ge left right →
      PairClassification S ge source leftTrace left rightTrace right
  | externalBuiltin
      (function : Function) (context : Expr → Expr) (k : Cont) (env : CEnv)
      (memory : Mem) (redex left right : Expr)
      (leftMemory rightMemory : Mem) (leftTrace rightTrace : Trace) :
      Context .RV .RV context →
      ExternalBuiltinFork S ge memory redex
        leftTrace left leftMemory rightTrace right rightMemory →
      PairClassification S ge
        (.ExprState function (context redex) k env memory)
        leftTrace (.ExprState function (context left) k env leftMemory)
        rightTrace (.ExprState function (context right) k env rightMemory)

namespace PairClassification

/-- A classification witness retains the two original outgoing transitions;
the external branch reconstructs them from the exposed builtin premises. -/
theorem steps
    {S : ExtSpec} {ge : CGenv} {source left right : CState}
    {leftTrace rightTrace : Trace}
    (h : PairClassification S ge source leftTrace left rightTrace right) :
    Estep S ge source leftTrace left ∧ Estep S ge source rightTrace right := by
  cases h with
  | joinable leftStep rightStep => exact ⟨leftStep, rightStep⟩
  | externalBuiltin function context k env memory redex left right
      leftMemory rightMemory leftTrace rightTrace contextProof fork =>
      cases fork with
      | intro ef types args ty leftArgs rightArgs leftTrace rightTrace
          leftValue rightValue leftMemory rightMemory leftCasts rightCasts
          sameArgs leftCall rightCall =>
          exact ⟨
            .step_rred context function (.Ebuiltin ef types args ty) k env memory
              leftTrace (.Eval leftValue ty) leftMemory
              (.red_builtin ef types args ty memory leftArgs leftTrace leftValue
                leftMemory leftCasts leftCall) contextProof,
            .step_rred context function (.Ebuiltin ef types args ty) k env memory
              rightTrace (.Eval rightValue ty) rightMemory
              (.red_builtin ef types args ty memory rightArgs rightTrace rightValue
                rightMemory rightCasts rightCall) contextProof⟩

/-- Both targets recorded by the classification are non-stuck. -/
theorem targets_nonstuck
    {S : ExtSpec} {ge : CGenv} {source left right : CState}
    {leftTrace rightTrace : Trace}
    (h : PairClassification S ge source leftTrace left rightTrace right) :
    left ≠ .Stuckstate ∧ right ≠ .Stuckstate := by
  cases h with
  | joinable _ _ leftNonstuck rightNonstuck =>
      exact ⟨leftNonstuck, rightNonstuck⟩
  | externalBuiltin => simp

end PairClassification

private theorem loadBitfield_deterministic
    {ty sz sg pos width memory address left right}
    (hl : LoadBitfield ty sz sg pos width memory address left)
    (hr : LoadBitfield ty sz sg pos width memory address right) : left = right := by
  cases hl
  cases hr
  grind

private theorem storeBitfield_deterministic
    {ty sz sg pos width memory address value leftMemory leftValue
      rightMemory rightValue}
    (hl : StoreBitfield ty sz sg pos width memory address value leftMemory leftValue)
    (hr : StoreBitfield ty sz sg pos width memory address value rightMemory rightValue) :
    leftMemory = rightMemory ∧ leftValue = rightValue := by
  cases hl
  cases hr
  grind

private theorem castArguments_deterministic
    {memory : Mem} {args : Exprlist} {types : List CType}
    {left right : List Val}
    (hl : CastArguments memory args types left)
    (hr : CastArguments memory args types right) : left = right := by
  induction hl generalizing right with
  | cast_args_nil => cases hr; rfl
  | cast_args_cons value ty args targetTy types castValue leftTail
      castHead castTail ih =>
      cases hr with
      | cast_args_cons _ _ _ _ _ castValue' rightTail
          castHead' castTail' =>
          have hcast : castValue = castValue' := by grind
          subst castValue'
          rw [ih castTail']

private theorem derefLoc_nonvolatile_deterministic
    {ge : CGenv} {ty : CType} {memory : Mem} {block : Block} {offset : Ptrofs}
    {bitfield : Bitfield} {leftTrace rightTrace : Trace} {left right : Val}
    (nonvolatile : VerifierWF.TypeNonvolatile ty)
    (hl : DerefLoc ge ty memory block offset bitfield leftTrace left)
    (hr : DerefLoc ge ty memory block offset bitfield rightTrace right) :
    leftTrace = rightTrace ∧ left = right := by
  have hnv := NonvolatileCsem.typeIsVolatile_false_of_typeNonvolatile nonvolatile
  have hls := PureCsem.derefLoc_nonvolatile_silent hnv hl
  have hrs := PureCsem.derefLoc_nonvolatile_silent hnv hr
  subst leftTrace
  subst rightTrace
  exact ⟨rfl,
    CstrategyDeterminism.derefLoc_nonvolatile_deterministic hnv hl hr⟩

/-- Assignment to a nonvolatile location is functional. -/
private theorem assignLoc_nonvolatile_deterministic
    {ge : CGenv} {ty : CType} {memory : Mem} {block : Block} {offset : Ptrofs}
    {bitfield : Bitfield} {value : Val}
    {leftTrace rightTrace : Trace} {leftMemory rightMemory : Mem}
    {leftValue rightValue : Val}
    (nonvolatile : VerifierWF.TypeNonvolatile ty)
    (hl : AssignLoc ge ty memory block offset bitfield value
      leftTrace leftMemory leftValue)
    (hr : AssignLoc ge ty memory block offset bitfield value
      rightTrace rightMemory rightValue) :
    leftTrace = rightTrace ∧ leftMemory = rightMemory ∧ leftValue = rightValue := by
  have hnv := NonvolatileCsem.typeIsVolatile_false_of_typeNonvolatile nonvolatile
  cases hl <;> cases hr <;> simp_all <;>
    grind [storeBitfield_deterministic]

/-- Classification of two reductions of the same nonvolatile head redex.
All ordinary cases are equal; `red_builtin` exposes the two external calls. -/
theorem sameRred_classify
    {S : ExtSpec} {ge : CGenv} {memory : Mem}
    {redex left right : Expr} {leftMemory rightMemory : Mem}
    {leftTrace rightTrace : Trace}
    (nonvolatile : NonvolatileExpr redex)
    (hl : Rred S ge redex memory leftTrace left leftMemory)
    (hr : Rred S ge redex memory rightTrace right rightMemory) :
    SameRredClassification S ge memory redex leftTrace left leftMemory
      rightTrace right rightMemory := by
  cases hl <;> cases hr <;> simp_all [NonvolatileExpr, Expr.typeof]
  all_goals try
    (apply SameRredClassification.equal <;>
      grind [derefLoc_nonvolatile_deterministic,
        assignLoc_nonvolatile_deterministic])
  case red_builtin.red_builtin =>
    rename_i ef types args ty leftArgs leftValue rightArgs rightValue
      leftCasts leftCall rightCasts rightCall
    have sameArgs := castArguments_deterministic leftCasts rightCasts
    exact .external (.intro ef types args ty leftArgs rightArgs
      leftTrace rightTrace leftValue rightValue leftMemory rightMemory
      leftCasts rightCasts sameArgs leftCall rightCall)

/-- Lift the same-head classification through one common Csem context. -/
theorem sameFocusedRred_classify
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory leftMemory rightMemory : Mem} {context : Expr → Expr}
    {redex left right : Expr} {leftTrace rightTrace : Trace}
    (contextNonvolatile : NonvolatileExpr (context redex))
    (contextProof : Context .RV .RV context)
    (hl : Rred S ge redex memory leftTrace left leftMemory)
    (hr : Rred S ge redex memory rightTrace right rightMemory) :
    PairClassification S ge
      (.ExprState function (context redex) k env memory)
      leftTrace (.ExprState function (context left) k env leftMemory)
      rightTrace (.ExprState function (context right) k env rightMemory) := by
  have redexNonvolatile : NonvolatileExpr redex :=
    NonvolatileCsem.nonvolatile_of_context contextProof redex
      contextNonvolatile
  cases sameRred_classify redexNonvolatile hl hr with
  | equal traceEq expressionEq memoryEq =>
      subst rightTrace
      subst right
      subst rightMemory
      exact .joinable (.step_rred context function redex k env memory
          leftTrace left leftMemory hl contextProof)
        (.step_rred context function redex k env memory
          leftTrace left leftMemory hr contextProof)
        (by simp) (by simp) rfl (LocalConfluence.joinable_of_eq rfl)
  | external fork =>
      exact .externalBuiltin function context k env memory redex left right
        leftMemory rightMemory leftTrace rightTrace contextProof fork

/-- Equal lvalue focuses are always the equality branch. -/
theorem sameFocusedLred_classify
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory leftMemory rightMemory : Mem} {context : Expr → Expr}
    {redex left right : Expr}
    (contextProof : Context .LV .RV context)
    (hl : Lred ge env redex memory left leftMemory)
    (hr : Lred ge env redex memory right rightMemory) :
    PairClassification S ge
      (.ExprState function (context redex) k env memory) E0
      (.ExprState function (context left) k env leftMemory) E0
      (.ExprState function (context right) k env rightMemory) := by
  obtain ⟨rfl, rfl⟩ := LocalConfluence.lred_deterministic hl hr
  exact .joinable
    (.step_lred context function redex k env memory left leftMemory hl contextProof)
    (.step_lred context function redex k env memory left leftMemory hr contextProof)
    (by simp) (by simp) rfl (LocalConfluence.joinable_of_eq rfl)

/-- Equal call focuses are always the equality branch. -/
theorem sameFocusedCallred_classify
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {context : Expr → Expr} {redex : Expr}
    {leftFd rightFd : CFundefC} {leftArgs rightArgs : List Val}
    {leftTy rightTy : CType}
    (contextProof : Context .RV .RV context)
    (hl : Callred ge redex memory leftFd leftArgs leftTy)
    (hr : Callred ge redex memory rightFd rightArgs rightTy) :
    PairClassification S ge
      (.ExprState function (context redex) k env memory) E0
      (.Callstate leftFd leftArgs (.Kcall function env context leftTy k) memory) E0
      (.Callstate rightFd rightArgs (.Kcall function env context rightTy k) memory) := by
  obtain ⟨rfl, rfl, rfl⟩ := LocalConfluence.callred_deterministic hl hr
  exact .joinable
    (.step_call context function redex k env memory leftFd leftArgs leftTy
      hl contextProof)
    (.step_call context function redex k env memory leftFd leftArgs leftTy
      hr contextProof)
    (by simp) (by simp) rfl (LocalConfluence.joinable_of_eq rfl)

/-! ## Disjoint-focus classifications -/

/-- Two silent reductions in disjoint binary operands are in the joinable
branch of the classification. -/
theorem binopDisjoint_classify
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {op : BinaryOperation}
    {left left' right right' : Expr} {ty : CType}
    (leftStep : PureCommutation.SilentExprStep S ge env memory .RV left left')
    (rightStep : PureCommutation.SilentExprStep S ge env memory .RV right right') :
    PairClassification S ge
      (.ExprState function (.Ebinop op left right ty) k env memory) E0
      (.ExprState function (.Ebinop op left' right ty) k env memory) E0
      (.ExprState function (.Ebinop op left right' ty) k env memory) :=
  by
    obtain ⟨_, sourceLeft, sourceRight, leftCommon, rightCommon⟩ :=
      PureCommutation.binop_silent_diamond (function := function) (k := k)
        leftStep rightStep
    exact .joinable sourceLeft sourceRight (by simp) (by simp) rfl
      (LocalConfluence.joinable_of_steps leftCommon rightCommon)

/-- Two silent reductions in the lvalue and rvalue of an assignment are in
the joinable branch. -/
theorem assignDisjoint_classify
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {left left' right right' : Expr} {ty : CType}
    (leftStep : PureCommutation.SilentExprStep S ge env memory .LV left left')
    (rightStep : PureCommutation.SilentExprStep S ge env memory .RV right right') :
    PairClassification S ge
      (.ExprState function (.Eassign left right ty) k env memory) E0
      (.ExprState function (.Eassign left' right ty) k env memory) E0
      (.ExprState function (.Eassign left right' ty) k env memory) :=
  by
    obtain ⟨_, sourceLeft, sourceRight, leftCommon, rightCommon⟩ :=
      PureCommutation.assign_silent_diamond (function := function) (k := k)
        leftStep rightStep
    exact .joinable sourceLeft sourceRight (by simp) (by simp) rfl
      (LocalConfluence.joinable_of_steps leftCommon rightCommon)

/-- Two silent reductions in the lvalue and rvalue of a compound assignment
are in the joinable branch. -/
theorem assignopDisjoint_classify
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {op : BinaryOperation}
    {left left' right right' : Expr} {resultTy ty : CType}
    (leftStep : PureCommutation.SilentExprStep S ge env memory .LV left left')
    (rightStep : PureCommutation.SilentExprStep S ge env memory .RV right right') :
    PairClassification S ge
      (.ExprState function (.Eassignop op left right resultTy ty) k env memory) E0
      (.ExprState function (.Eassignop op left' right resultTy ty) k env memory) E0
      (.ExprState function (.Eassignop op left right' resultTy ty) k env memory) :=
  by
    obtain ⟨_, sourceLeft, sourceRight, leftCommon, rightCommon⟩ :=
      PureCommutation.assignop_silent_diamond (function := function) (k := k)
        leftStep rightStep
    exact .joinable sourceLeft sourceRight (by simp) (by simp) rfl
      (LocalConfluence.joinable_of_steps leftCommon rightCommon)

/-- Two arbitrary distinct argument positions of a builtin are in the
joinable branch. -/
theorem builtinArgsDisjoint_classify
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {source left right common : Exprlist}
    (positions : PureCommutation.DisjointSilentExprListSteps
      S ge env memory source left right common)
    (ef : ExternalFunction) (types : List CType) (ty : CType) :
    PairClassification S ge
      (.ExprState function (.Ebuiltin ef types source ty) k env memory) E0
      (.ExprState function (.Ebuiltin ef types left ty) k env memory) E0
      (.ExprState function (.Ebuiltin ef types right ty) k env memory) :=
  by
    obtain ⟨sourceLeft, sourceRight, leftCommon, rightCommon⟩ :=
      positions.builtinDiamond function k ef types ty
    exact .joinable sourceLeft sourceRight (by simp) (by simp) rfl
      (LocalConfluence.joinable_of_steps leftCommon rightCommon)

/-- Two arbitrary distinct argument positions of a call are in the joinable
branch. -/
theorem callArgsDisjoint_classify
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {source left right common : Exprlist}
    {callee : Expr} {ty : CType}
    (positions : PureCommutation.DisjointSilentExprListSteps
      S ge env memory source left right common) :
    PairClassification S ge
      (.ExprState function (.Ecall callee source ty) k env memory) E0
      (.ExprState function (.Ecall callee left ty) k env memory) E0
      (.ExprState function (.Ecall callee right ty) k env memory) :=
  by
    obtain ⟨sourceLeft, sourceRight, leftCommon, rightCommon⟩ :=
      positions.callDiamond function k callee ty
    exact .joinable sourceLeft sourceRight (by simp) (by simp) rfl
      (LocalConfluence.joinable_of_steps leftCommon rightCommon)

/-- A callee reduction and a reduction at any argument position are in the
joinable branch. -/
theorem callCalleeArgDisjoint_classify
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {callee callee' : Expr} {args args' : Exprlist} {ty : CType}
    (calleeStep : PureCommutation.SilentExprStep
      S ge env memory .RV callee callee')
    (argStep : PureCommutation.SilentExprListStep
      S ge env memory args args') :
    PairClassification S ge
      (.ExprState function (.Ecall callee args ty) k env memory) E0
      (.ExprState function (.Ecall callee' args ty) k env memory) E0
      (.ExprState function (.Ecall callee args' ty) k env memory) :=
  by
    have sourceCallee : Estep S ge
        (.ExprState function (.Ecall callee args ty) k env memory) E0
        (.ExprState function (.Ecall callee' args ty) k env memory) :=
      (calleeStep.lift
        (.ctx_call_left .RV (fun x => x) args ty (.ctx_top .RV))).toEstep
          function k
    have sourceArg : Estep S ge
        (.ExprState function (.Ecall callee args ty) k env memory) E0
        (.ExprState function (.Ecall callee args' ty) k env memory) :=
      argStep.toCallEstep function k callee ty
    exact .joinable sourceCallee sourceArg (by simp) (by simp) rfl
      (LocalConfluence.call_callee_arg_disjoint_joinable calleeStep argStep)

end EstepClassification
end SafeCompCert
