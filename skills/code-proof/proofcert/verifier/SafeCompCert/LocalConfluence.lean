/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.PureCommutation
import SafeCompCert.WfCsemStrategy
import SafeCompCert.CstrategyDeterminism

/-!
# Local confluence at the Csem/Cstrategy boundary

This file packages the local diamonds used by the reordering argument.  It
separates the semantic conclusion (`EstepJoinable`) from the syntactic
classification of two redex occurrences.  The concrete theorems below cover
equal head redexes and disjoint operands of every unordered expression form
handled by `PureCommutation`.
-/

namespace SafeCompCert
namespace LocalConfluence

open CompCert
open WfCsemStrategy

/-- Two C states join by silent Csem expression reductions.  Equality is
included by the reflexive `Star` case. -/
def EstepJoinable (S : ExtSpec) (ge : CGenv) (left right : CState) : Prop :=
  ∃ common,
    Smallstep.Star (Estep S ge) left E0 common ∧
    Smallstep.Star (Estep S ge) right E0 common

/-- Equality is the zero-step local-confluence case. -/
theorem joinable_of_eq
    {S : ExtSpec} {ge : CGenv} {left right : CState} (h : left = right) :
    EstepJoinable S ge left right := by
  subst right
  exact ⟨left, .refl _, .refl _⟩

/-- A one-step diamond is in particular a silent-star join. -/
theorem joinable_of_steps
    {S : ExtSpec} {ge : CGenv} {left right common : CState}
    (hl : Estep S ge left E0 common) (hr : Estep S ge right E0 common) :
    EstepJoinable S ge left right :=
  ⟨common, .one hl, .one hr⟩

/-- Lvalue head reduction is functional. -/
theorem lred_deterministic
    {ge : CGenv} {env : CEnv} {redex left right : Expr}
    {memory leftMemory rightMemory : Mem}
    (hl : Lred ge env redex memory left leftMemory)
    (hr : Lred ge env redex memory right rightMemory) :
    left = right ∧ leftMemory = rightMemory := by
  cases hl <;> cases hr <;> grind

/-- A pure, nonvolatile rvalue head reduction is functional, including its
trace and resulting memory. -/
theorem pure_rred_deterministic
    {S : ExtSpec} {ge : CGenv} {redex left right : Expr}
    {memory leftMemory rightMemory : Mem} {leftTrace rightTrace : Trace}
    (pure : VerifierWF.EffectFree redex)
    (nonvolatile : typeIsVolatile redex.typeof = false)
    (hl : Rred S ge redex memory leftTrace left leftMemory)
    (hr : Rred S ge redex memory rightTrace right rightMemory) :
    leftTrace = rightTrace ∧ left = right ∧ leftMemory = rightMemory := by
  obtain ⟨leftSilent, leftSame⟩ :=
    PureCsem.effectFree_rred_silent_memory pure nonvolatile hl
  obtain ⟨rightSilent, rightSame⟩ :=
    PureCsem.effectFree_rred_silent_memory pure nonvolatile hr
  subst leftTrace
  subst rightTrace
  subst leftMemory
  subst rightMemory
  constructor
  · rfl
  constructor
  · cases hl <;> cases hr <;>
      simp_all [VerifierWF.EffectFree, VerifierWF.effectFreeExpr, Expr.typeof] <;>
      grind [CstrategyDeterminism.derefLoc_nonvolatile_deterministic]
  · rfl

/-- Casting an already evaluated argument list is functional. -/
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

/-- Resolving the same call redex determines its fundef, argument values, and
result type.  External execution has not happened yet at `Callred`. -/
theorem callred_deterministic
    {ge : CGenv} {redex : Expr} {memory : Mem}
    {leftFd rightFd : CFundefC} {leftArgs rightArgs : List Val}
    {leftTy rightTy : CType}
    (hl : Callred ge redex memory leftFd leftArgs leftTy)
    (hr : Callred ge redex memory rightFd rightArgs rightTy) :
    leftFd = rightFd ∧ leftArgs = rightArgs ∧ leftTy = rightTy := by
  cases hl <;> cases hr <;> grind [castArguments_deterministic]

/-- Two uses of the same lvalue head redex below the same context have the
same target. -/
theorem same_lred_target
    {_S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory leftMemory rightMemory : Mem} {context : Expr → Expr}
    {redex left right : Expr}
    (hl : Lred ge env redex memory left leftMemory)
    (hr : Lred ge env redex memory right rightMemory) :
    CState.ExprState function (context left) k env leftMemory =
      CState.ExprState function (context right) k env rightMemory := by
  obtain ⟨rfl, rfl⟩ := lred_deterministic hl hr
  rfl

/-- Two uses of the same pure nonvolatile rvalue head redex below the same
context have equal traces and equal targets. -/
theorem same_rred_trace_target
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory leftMemory rightMemory : Mem} {context : Expr → Expr}
    {redex left right : Expr} {leftTrace rightTrace : Trace}
    (pure : VerifierWF.EffectFree redex)
    (nonvolatile : typeIsVolatile redex.typeof = false)
    (hl : Rred S ge redex memory leftTrace left leftMemory)
    (hr : Rred S ge redex memory rightTrace right rightMemory) :
    leftTrace = rightTrace ∧
      CState.ExprState function (context left) k env leftMemory =
        CState.ExprState function (context right) k env rightMemory := by
  obtain ⟨htrace, rfl, rfl⟩ := pure_rred_deterministic pure nonvolatile hl hr
  exact ⟨htrace, rfl⟩

/-- Two call transitions that focus the same `Callred` have the same target
call state. -/
theorem same_callred_target
    {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {context : Expr → Expr} {redex : Expr}
    {leftFd rightFd : CFundefC} {leftArgs rightArgs : List Val}
    {leftTy rightTy : CType}
    (hl : Callred ge redex memory leftFd leftArgs leftTy)
    (hr : Callred ge redex memory rightFd rightArgs rightTy) :
    CState.Callstate leftFd leftArgs
        (.Kcall function env context leftTy k) memory =
      CState.Callstate rightFd rightArgs
        (.Kcall function env context rightTy k) memory := by
  obtain ⟨rfl, rfl, rfl⟩ := callred_deterministic hl hr
  rfl

/-! ## Disjoint-context critical pairs -/

/-- The binary-operand diamond as a local-confluence result. -/
theorem binop_disjoint_joinable
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {op : BinaryOperation}
    {left left' right right' : Expr} {ty : CType}
    (leftStep : PureCommutation.SilentExprStep S ge env memory .RV left left')
    (rightStep : PureCommutation.SilentExprStep S ge env memory .RV right right') :
    EstepJoinable S ge
      (.ExprState function (.Ebinop op left' right ty) k env memory)
      (.ExprState function (.Ebinop op left right' ty) k env memory) := by
  obtain ⟨common, _, _, hl, hr⟩ :=
    PureCommutation.binop_silent_diamond (function := function) (k := k)
      leftStep rightStep
  exact joinable_of_steps hl hr

/-- The assignment-operand diamond as a local-confluence result. -/
theorem assign_disjoint_joinable
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {left left' right right' : Expr} {ty : CType}
    (leftStep : PureCommutation.SilentExprStep S ge env memory .LV left left')
    (rightStep : PureCommutation.SilentExprStep S ge env memory .RV right right') :
    EstepJoinable S ge
      (.ExprState function (.Eassign left' right ty) k env memory)
      (.ExprState function (.Eassign left right' ty) k env memory) := by
  obtain ⟨common, _, _, hl, hr⟩ :=
    PureCommutation.assign_silent_diamond (function := function) (k := k)
      leftStep rightStep
  exact joinable_of_steps hl hr

/-- The compound-assignment operand diamond as a local-confluence result. -/
theorem assignop_disjoint_joinable
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {op : BinaryOperation}
    {left left' right right' : Expr} {resultTy ty : CType}
    (leftStep : PureCommutation.SilentExprStep S ge env memory .LV left left')
    (rightStep : PureCommutation.SilentExprStep S ge env memory .RV right right') :
    EstepJoinable S ge
      (.ExprState function (.Eassignop op left' right resultTy ty) k env memory)
      (.ExprState function (.Eassignop op left right' resultTy ty) k env memory) := by
  obtain ⟨common, _, _, hl, hr⟩ :=
    PureCommutation.assignop_silent_diamond (function := function) (k := k)
      leftStep rightStep
  exact joinable_of_steps hl hr

/-- Arbitrary disjoint builtin-argument positions are locally confluent. -/
theorem builtin_args_disjoint_joinable
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {source left right common : Exprlist}
    (h : PureCommutation.DisjointSilentExprListSteps
      S ge env memory source left right common)
    (ef : ExternalFunction) (types : List CType) (ty : CType) :
    EstepJoinable S ge
      (.ExprState function (.Ebuiltin ef types left ty) k env memory)
      (.ExprState function (.Ebuiltin ef types right ty) k env memory) := by
  obtain ⟨_, _, hl, hr⟩ := h.builtinDiamond function k ef types ty
  exact joinable_of_steps hl hr

/-- Arbitrary disjoint call-argument positions are locally confluent. -/
theorem call_args_disjoint_joinable
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {source left right common : Exprlist}
    (h : PureCommutation.DisjointSilentExprListSteps
      S ge env memory source left right common)
    (callee : Expr) (ty : CType) :
    EstepJoinable S ge
      (.ExprState function (.Ecall callee left ty) k env memory)
      (.ExprState function (.Ecall callee right ty) k env memory) := by
  obtain ⟨_, _, hl, hr⟩ := h.callDiamond function k callee ty
  exact joinable_of_steps hl hr

/-- A pure reduction in the callee and an arbitrary focused pure reduction in
the argument list commute.  Together with `call_args_disjoint_joinable`, this
covers all pairs of distinct unordered positions of a call. -/
theorem call_callee_arg_disjoint_joinable
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {callee callee' : Expr}
    {args args' : Exprlist} {ty : CType}
    (calleeStep : PureCommutation.SilentExprStep
      S ge env memory .RV callee callee')
    (argStep : PureCommutation.SilentExprListStep
      S ge env memory args args') :
    EstepJoinable S ge
      (.ExprState function (.Ecall callee' args ty) k env memory)
      (.ExprState function (.Ecall callee args' ty) k env memory) := by
  have calleeThenArg : Estep S ge
      (.ExprState function (.Ecall callee' args ty) k env memory) E0
      (.ExprState function (.Ecall callee' args' ty) k env memory) :=
    argStep.toCallEstep function k callee' ty
  have argThenCallee : Estep S ge
      (.ExprState function (.Ecall callee args' ty) k env memory) E0
      (.ExprState function (.Ecall callee' args' ty) k env memory) :=
    (calleeStep.lift
      (.ctx_call_left .RV (fun x => x) args' ty (.ctx_top .RV))).toEstep
        function k
  exact joinable_of_steps calleeThenArg argThenCallee

end LocalConfluence
end SafeCompCert
