/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.PureCsem
import CompCert.Cfrontend.Cstrategy

/-!
# Commuting independent pure Csem reductions

The unrestricted C semantics may reduce either operand of constructs whose
evaluation order is unspecified.  These elementary diamonds record that two
head reductions in disjoint, effect-free operands commute when their accessed
types are nonvolatile.  `PureCsem` discharges the important semantic part:
both reductions are silent and leave memory unchanged.

The statements deliberately stay at the `Rred`/`Lred` boundary.  They can be
lifted through larger contexts with `Context.compose` when the global
reordering argument chooses a redex below one of these operands.
-/

namespace SafeCompCert
namespace PureCommutation

open CompCert

/-- A Csem expression reduction which is already known to be silent and to
preserve memory.  The `Kind` index records whether the surrounding expression
expects an l-value or an r-value. -/
inductive SilentExprStep (S : ExtSpec) (ge : CGenv) (env : CEnv) (memory : Mem) :
    Kind → Expr → Expr → Prop where
  | lred {to : Kind} (context : Expr → Expr) {redex redex' : Expr} :
      Lred ge env redex memory redex' memory →
      Context .LV to context →
      SilentExprStep S ge env memory to (context redex) (context redex')
  | rred {to : Kind} (context : Expr → Expr) {redex redex' : Expr} :
      Rred S ge redex memory E0 redex' memory →
      Context .RV to context →
      SilentExprStep S ge env memory to (context redex) (context redex')

namespace SilentExprStep

/-- Package any lvalue head reduction as a silent, memory-preserving step. -/
theorem ofLred
    {S : ExtSpec} {ge : CGenv} {env : CEnv} {memory memory' : Mem}
    {redex redex' : Expr} (h : Lred ge env redex memory redex' memory') :
    SilentExprStep S ge env memory .LV redex redex' := by
  have hm := PureCsem.lred_memory_unchanged h
  subst memory'
  exact .lred (fun x => x) h (.ctx_top .LV)

/-- Package a pure, nonvolatile rvalue head reduction. -/
theorem ofRred
    {S : ExtSpec} {ge : CGenv} {env : CEnv} {memory memory' : Mem}
    {trace : Trace} {redex redex' : Expr}
    (pure : VerifierWF.EffectFree redex)
    (nonvolatile : typeIsVolatile redex.typeof = false)
    (h : Rred S ge redex memory trace redex' memory') :
    SilentExprStep S ge env memory .RV redex redex' := by
  obtain ⟨silent, sameMemory⟩ :=
    PureCsem.effectFree_rred_silent_memory pure nonvolatile h
  subst trace
  subst memory'
  exact .rred (fun x => x) h (.ctx_top .RV)

/-- Lift a silent expression reduction through a Csem expression context. -/
theorem lift
    {S : ExtSpec} {ge : CGenv} {env : CEnv} {memory : Mem}
    {innerKind outerKind : Kind} {source target : Expr}
    (h : SilentExprStep S ge env memory innerKind source target)
    {outer : Expr → Expr} (houter : Context innerKind outerKind outer) :
    SilentExprStep S ge env memory outerKind (outer source) (outer target) := by
  cases h with
  | lred inner headRed innerContext =>
      exact SilentExprStep.lred (fun x => outer (inner x))
        headRed (Cstrategy.Context.compose houter innerContext)
  | rred inner headRed innerContext =>
      exact SilentExprStep.rred (fun x => outer (inner x))
        headRed (Cstrategy.Context.compose houter innerContext)

/-- At rvalue kind, a silent expression reduction is a Csem expression
transition in any fixed function/continuation. -/
theorem toEstep
    {S : ExtSpec} {ge : CGenv} {env : CEnv} {memory : Mem}
    {source target : Expr}
    (h : SilentExprStep S ge env memory .RV source target)
    (function : Function) (k : Cont) :
    Estep S ge (.ExprState function source k env memory) E0
      (.ExprState function target k env memory) := by
  cases h with
  | lred context headRed contextProof =>
      exact .step_lred _ _ _ _ _ _ _ _ headRed contextProof
  | rred context headRed contextProof =>
      exact .step_rred _ _ _ _ _ _ _ _ _ headRed contextProof

end SilentExprStep

/-- Kind-indexed form of the binary-operand diamond.  Unlike
`binop_rred_diamond`, this also covers reductions nested below an operand's
own context. -/
theorem binop_silent_diamond
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {op : BinaryOperation}
    {left left' right right' : Expr} {ty : CType}
    (leftStep : SilentExprStep S ge env memory .RV left left')
    (rightStep : SilentExprStep S ge env memory .RV right right') :
    ∃ common,
      Estep S ge
          (.ExprState function (.Ebinop op left right ty) k env memory) E0
          (.ExprState function (.Ebinop op left' right ty) k env memory) ∧
      Estep S ge
          (.ExprState function (.Ebinop op left right ty) k env memory) E0
          (.ExprState function (.Ebinop op left right' ty) k env memory) ∧
      Estep S ge (.ExprState function (.Ebinop op left' right ty) k env memory)
          E0 common ∧
      Estep S ge (.ExprState function (.Ebinop op left right' ty) k env memory)
          E0 common := by
  refine ⟨.ExprState function (.Ebinop op left' right' ty) k env memory,
    (leftStep.lift
      (.ctx_binop_left .RV (fun x => x) op right ty (.ctx_top .RV))).toEstep
        function k,
    (rightStep.lift
      (.ctx_binop_right .RV (fun x => x) op left ty (.ctx_top .RV))).toEstep
        function k,
    (rightStep.lift
      (.ctx_binop_right .RV (fun x => x) op left' ty (.ctx_top .RV))).toEstep
        function k,
    (leftStep.lift
      (.ctx_binop_left .RV (fun x => x) op right' ty (.ctx_top .RV))).toEstep
        function k⟩

/-- Silent reductions inside the l-value and r-value operands of assignment
commute. -/
theorem assign_silent_diamond
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {left left' right right' : Expr} {ty : CType}
    (leftStep : SilentExprStep S ge env memory .LV left left')
    (rightStep : SilentExprStep S ge env memory .RV right right') :
    ∃ common,
      Estep S ge
          (.ExprState function (.Eassign left right ty) k env memory) E0
          (.ExprState function (.Eassign left' right ty) k env memory) ∧
      Estep S ge
          (.ExprState function (.Eassign left right ty) k env memory) E0
          (.ExprState function (.Eassign left right' ty) k env memory) ∧
      Estep S ge (.ExprState function (.Eassign left' right ty) k env memory)
          E0 common ∧
      Estep S ge (.ExprState function (.Eassign left right' ty) k env memory)
          E0 common := by
  refine ⟨.ExprState function (.Eassign left' right' ty) k env memory,
    (leftStep.lift
      (.ctx_assign_left .LV (fun x => x) right ty (.ctx_top .LV))).toEstep
        function k,
    (rightStep.lift
      (.ctx_assign_right .RV (fun x => x) left ty (.ctx_top .RV))).toEstep
        function k,
    (rightStep.lift
      (.ctx_assign_right .RV (fun x => x) left' ty (.ctx_top .RV))).toEstep
        function k,
    (leftStep.lift
      (.ctx_assign_left .LV (fun x => x) right' ty (.ctx_top .LV))).toEstep
        function k⟩

/-- Silent reductions inside the l-value and r-value operands of compound
assignment commute. -/
theorem assignop_silent_diamond
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {op : BinaryOperation}
    {left left' right right' : Expr} {resultTy ty : CType}
    (leftStep : SilentExprStep S ge env memory .LV left left')
    (rightStep : SilentExprStep S ge env memory .RV right right') :
    ∃ common,
      Estep S ge
          (.ExprState function (.Eassignop op left right resultTy ty) k env memory) E0
          (.ExprState function (.Eassignop op left' right resultTy ty) k env memory) ∧
      Estep S ge
          (.ExprState function (.Eassignop op left right resultTy ty) k env memory) E0
          (.ExprState function (.Eassignop op left right' resultTy ty) k env memory) ∧
      Estep S ge
          (.ExprState function (.Eassignop op left' right resultTy ty) k env memory)
          E0 common ∧
      Estep S ge
          (.ExprState function (.Eassignop op left right' resultTy ty) k env memory)
          E0 common := by
  refine ⟨.ExprState function (.Eassignop op left' right' resultTy ty) k env memory,
    (leftStep.lift
      (.ctx_assignop_left .LV (fun x => x) op right resultTy ty
        (.ctx_top .LV))).toEstep function k,
    (rightStep.lift
      (.ctx_assignop_right .RV (fun x => x) op left resultTy ty
        (.ctx_top .RV))).toEstep function k,
    (rightStep.lift
      (.ctx_assignop_right .RV (fun x => x) op left' resultTy ty
        (.ctx_top .RV))).toEstep function k,
    (leftStep.lift
      (.ctx_assignop_left .LV (fun x => x) op right' resultTy ty
        (.ctx_top .LV))).toEstep function k⟩

/-- Silent reductions in the first two positions of a builtin argument list
commute.  Each argument step may itself occur below an arbitrary expression
context. -/
theorem builtin_two_args_silent_diamond
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {ef : ExternalFunction} {types : List CType}
    {left left' right right' : Expr} {tail : Exprlist} {ty : CType}
    (leftStep : SilentExprStep S ge env memory .RV left left')
    (rightStep : SilentExprStep S ge env memory .RV right right') :
    ∃ common,
      Estep S ge
          (.ExprState function
            (.Ebuiltin ef types (.Econs left (.Econs right tail)) ty) k env memory) E0
          (.ExprState function
            (.Ebuiltin ef types (.Econs left' (.Econs right tail)) ty) k env memory) ∧
      Estep S ge
          (.ExprState function
            (.Ebuiltin ef types (.Econs left (.Econs right tail)) ty) k env memory) E0
          (.ExprState function
            (.Ebuiltin ef types (.Econs left (.Econs right' tail)) ty) k env memory) ∧
      Estep S ge
          (.ExprState function
            (.Ebuiltin ef types (.Econs left' (.Econs right tail)) ty) k env memory)
          E0 common ∧
      Estep S ge
          (.ExprState function
            (.Ebuiltin ef types (.Econs left (.Econs right' tail)) ty) k env memory)
          E0 common := by
  refine ⟨.ExprState function
    (.Ebuiltin ef types (.Econs left' (.Econs right' tail)) ty) k env memory,
    (leftStep.lift
      (.ctx_builtin .RV (fun x => .Econs x (.Econs right tail)) ef types ty
        (.ctx_list_head .RV (fun x => x) (.Econs right tail)
          (.ctx_top .RV)))).toEstep function k,
    (rightStep.lift
      (.ctx_builtin .RV (fun x => .Econs left (.Econs x tail)) ef types ty
        (.ctx_list_tail .RV (fun x => .Econs x tail) left
          (.ctx_list_head .RV (fun x => x) tail
            (.ctx_top .RV))))).toEstep function k,
    (rightStep.lift
      (.ctx_builtin .RV (fun x => .Econs left' (.Econs x tail)) ef types ty
        (.ctx_list_tail .RV (fun x => .Econs x tail) left'
          (.ctx_list_head .RV (fun x => x) tail
            (.ctx_top .RV))))).toEstep function k,
    (leftStep.lift
      (.ctx_builtin .RV (fun x => .Econs x (.Econs right' tail)) ef types ty
        (.ctx_list_head .RV (fun x => x) (.Econs right' tail)
          (.ctx_top .RV)))).toEstep function k⟩

/-- The corresponding two-argument diamond underneath a function call. -/
theorem call_two_args_silent_diamond
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {callee : Expr}
    {left left' right right' : Expr} {tail : Exprlist} {ty : CType}
    (leftStep : SilentExprStep S ge env memory .RV left left')
    (rightStep : SilentExprStep S ge env memory .RV right right') :
    ∃ common,
      Estep S ge
          (.ExprState function
            (.Ecall callee (.Econs left (.Econs right tail)) ty) k env memory) E0
          (.ExprState function
            (.Ecall callee (.Econs left' (.Econs right tail)) ty) k env memory) ∧
      Estep S ge
          (.ExprState function
            (.Ecall callee (.Econs left (.Econs right tail)) ty) k env memory) E0
          (.ExprState function
            (.Ecall callee (.Econs left (.Econs right' tail)) ty) k env memory) ∧
      Estep S ge
          (.ExprState function
            (.Ecall callee (.Econs left' (.Econs right tail)) ty) k env memory)
          E0 common ∧
      Estep S ge
          (.ExprState function
            (.Ecall callee (.Econs left (.Econs right' tail)) ty) k env memory)
          E0 common := by
  refine ⟨.ExprState function
    (.Ecall callee (.Econs left' (.Econs right' tail)) ty) k env memory,
    (leftStep.lift
      (.ctx_call_right .RV (fun x => .Econs x (.Econs right tail)) callee ty
        (.ctx_list_head .RV (fun x => x) (.Econs right tail)
          (.ctx_top .RV)))).toEstep function k,
    (rightStep.lift
      (.ctx_call_right .RV (fun x => .Econs left (.Econs x tail)) callee ty
        (.ctx_list_tail .RV (fun x => .Econs x tail) left
          (.ctx_list_head .RV (fun x => x) tail
            (.ctx_top .RV))))).toEstep function k,
    (rightStep.lift
      (.ctx_call_right .RV (fun x => .Econs left' (.Econs x tail)) callee ty
        (.ctx_list_tail .RV (fun x => .Econs x tail) left'
          (.ctx_list_head .RV (fun x => x) tail
            (.ctx_top .RV))))).toEstep function k,
    (leftStep.lift
      (.ctx_call_right .RV (fun x => .Econs x (.Econs right' tail)) callee ty
        (.ctx_list_head .RV (fun x => x) (.Econs right' tail)
          (.ctx_top .RV)))).toEstep function k⟩

/-! ## Arbitrary disjoint positions in expression lists -/

/-- One silent expression reduction focused at an arbitrary position of an
expression list. -/
inductive SilentExprListStep (S : ExtSpec) (ge : CGenv) (env : CEnv)
    (memory : Mem) : Exprlist → Exprlist → Prop where
  | atHead {source target : Expr} (tail : Exprlist) :
      SilentExprStep S ge env memory .RV source target →
      SilentExprListStep S ge env memory (.Econs source tail) (.Econs target tail)
  | inTail (head : Expr) {source target : Exprlist} :
      SilentExprListStep S ge env memory source target →
      SilentExprListStep S ge env memory (.Econs head source) (.Econs head target)

namespace SilentExprListStep

/-- Expose an arbitrary list focus as a `Contextlist`, together with the
silent reduction at that focus. -/
theorem exists_context
    {S : ExtSpec} {ge : CGenv} {env : CEnv} {memory : Mem}
    {source target : Exprlist}
    (h : SilentExprListStep S ge env memory source target) :
    ∃ focus focus' context,
      source = context focus ∧ target = context focus' ∧
      Contextlist .RV context ∧
      SilentExprStep S ge env memory .RV focus focus' := by
  induction h with
  | atHead tail step =>
      exact ⟨_, _, fun x => .Econs x tail, rfl, rfl,
        .ctx_list_head .RV (fun x => x) tail (.ctx_top .RV), step⟩
  | inTail head step ih =>
      obtain ⟨focus, focus', context, rfl, rfl, hcontext, hfocus⟩ := ih
      exact ⟨focus, focus', fun x => .Econs head (context x), rfl, rfl,
        .ctx_list_tail .RV context head hcontext, hfocus⟩

/-- Lift a focused list reduction underneath a builtin expression. -/
theorem toBuiltinEstep
    {S : ExtSpec} {ge : CGenv} {env : CEnv} {memory : Mem}
    {source target : Exprlist}
    (h : SilentExprListStep S ge env memory source target)
    (function : Function) (k : Cont) (ef : ExternalFunction)
    (types : List CType) (ty : CType) :
    Estep S ge (.ExprState function (.Ebuiltin ef types source ty) k env memory) E0
      (.ExprState function (.Ebuiltin ef types target ty) k env memory) := by
  obtain ⟨focus, focus', context, rfl, rfl, hcontext, hfocus⟩ := h.exists_context
  exact (hfocus.lift (.ctx_builtin .RV context ef types ty hcontext)).toEstep
    function k

/-- Lift a focused list reduction underneath a function call. -/
theorem toCallEstep
    {S : ExtSpec} {ge : CGenv} {env : CEnv} {memory : Mem}
    {source target : Exprlist}
    (h : SilentExprListStep S ge env memory source target)
    (function : Function) (k : Cont) (callee : Expr) (ty : CType) :
    Estep S ge (.ExprState function (.Ecall callee source ty) k env memory) E0
      (.ExprState function (.Ecall callee target ty) k env memory) := by
  obtain ⟨focus, focus', context, rfl, rfl, hcontext, hfocus⟩ := h.exists_context
  exact (hfocus.lift (.ctx_call_right .RV context callee ty hcontext)).toEstep
    function k

end SilentExprListStep

/-- Two distinct focused positions of an expression list, together with the
two one-step results and their common successor.  `headTail` and `tailHead`
orient the two reductions; `inTail` permits an arbitrary shared prefix. -/
inductive DisjointSilentExprListSteps
    (S : ExtSpec) (ge : CGenv) (env : CEnv) (memory : Mem) :
    Exprlist → Exprlist → Exprlist → Exprlist → Prop where
  | headTail {head head' : Expr} {tail tail' : Exprlist} :
      SilentExprStep S ge env memory .RV head head' →
      SilentExprListStep S ge env memory tail tail' →
      DisjointSilentExprListSteps S ge env memory
        (.Econs head tail) (.Econs head' tail) (.Econs head tail')
        (.Econs head' tail')
  | tailHead {head head' : Expr} {tail tail' : Exprlist} :
      SilentExprStep S ge env memory .RV head head' →
      SilentExprListStep S ge env memory tail tail' →
      DisjointSilentExprListSteps S ge env memory
        (.Econs head tail) (.Econs head tail') (.Econs head' tail)
        (.Econs head' tail')
  | inTail (head : Expr) {source left right common : Exprlist} :
      DisjointSilentExprListSteps S ge env memory source left right common →
      DisjointSilentExprListSteps S ge env memory
        (.Econs head source) (.Econs head left) (.Econs head right)
        (.Econs head common)

namespace DisjointSilentExprListSteps

/-- A disjoint-focus witness contains the four list edges of its diamond. -/
theorem listSteps
    {S : ExtSpec} {ge : CGenv} {env : CEnv} {memory : Mem}
    {source left right common : Exprlist}
    (h : DisjointSilentExprListSteps S ge env memory source left right common) :
    SilentExprListStep S ge env memory source left ∧
    SilentExprListStep S ge env memory source right ∧
    SilentExprListStep S ge env memory left common ∧
    SilentExprListStep S ge env memory right common := by
  induction h with
  | headTail headStep tailStep =>
      exact ⟨.atHead _ headStep, .inTail _ tailStep,
        .inTail _ tailStep, .atHead _ headStep⟩
  | tailHead headStep tailStep =>
      exact ⟨.inTail _ tailStep, .atHead _ headStep,
        .atHead _ headStep, .inTail _ tailStep⟩
  | inTail head _ ih =>
      exact ⟨.inTail head ih.1, .inTail head ih.2.1,
        .inTail head ih.2.2.1, .inTail head ih.2.2.2⟩

/-- Lift the arbitrary-position list diamond under a builtin. -/
theorem builtinDiamond
    {S : ExtSpec} {ge : CGenv} {env : CEnv} {memory : Mem}
    {source left right common : Exprlist}
    (h : DisjointSilentExprListSteps S ge env memory source left right common)
    (function : Function) (k : Cont) (ef : ExternalFunction)
    (types : List CType) (ty : CType) :
    Estep S ge (.ExprState function (.Ebuiltin ef types source ty) k env memory) E0
        (.ExprState function (.Ebuiltin ef types left ty) k env memory) ∧
    Estep S ge (.ExprState function (.Ebuiltin ef types source ty) k env memory) E0
        (.ExprState function (.Ebuiltin ef types right ty) k env memory) ∧
    Estep S ge (.ExprState function (.Ebuiltin ef types left ty) k env memory) E0
        (.ExprState function (.Ebuiltin ef types common ty) k env memory) ∧
    Estep S ge (.ExprState function (.Ebuiltin ef types right ty) k env memory) E0
        (.ExprState function (.Ebuiltin ef types common ty) k env memory) := by
  obtain ⟨sourceLeft, sourceRight, leftCommon, rightCommon⟩ := h.listSteps
  exact ⟨sourceLeft.toBuiltinEstep function k ef types ty,
    sourceRight.toBuiltinEstep function k ef types ty,
    leftCommon.toBuiltinEstep function k ef types ty,
    rightCommon.toBuiltinEstep function k ef types ty⟩

/-- Lift the arbitrary-position list diamond under a function call. -/
theorem callDiamond
    {S : ExtSpec} {ge : CGenv} {env : CEnv} {memory : Mem}
    {source left right common : Exprlist}
    (h : DisjointSilentExprListSteps S ge env memory source left right common)
    (function : Function) (k : Cont) (callee : Expr) (ty : CType) :
    Estep S ge (.ExprState function (.Ecall callee source ty) k env memory) E0
        (.ExprState function (.Ecall callee left ty) k env memory) ∧
    Estep S ge (.ExprState function (.Ecall callee source ty) k env memory) E0
        (.ExprState function (.Ecall callee right ty) k env memory) ∧
    Estep S ge (.ExprState function (.Ecall callee left ty) k env memory) E0
        (.ExprState function (.Ecall callee common ty) k env memory) ∧
    Estep S ge (.ExprState function (.Ecall callee right ty) k env memory) E0
        (.ExprState function (.Ecall callee common ty) k env memory) := by
  obtain ⟨sourceLeft, sourceRight, leftCommon, rightCommon⟩ := h.listSteps
  exact ⟨sourceLeft.toCallEstep function k callee ty,
    sourceRight.toCallEstep function k callee ty,
    leftCommon.toCallEstep function k callee ty,
    rightCommon.toCallEstep function k callee ty⟩

end DisjointSilentExprListSteps

/-- A silent, memory-preserving expression transition can be lifted through
an arbitrary rvalue context.  The shape of the source and target rules rules
out call and stuck transitions automatically. -/
theorem estep_expr_context
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {expression expression' : Expr}
    (step : Estep S ge (.ExprState function expression k env memory) E0
      (.ExprState function expression' k env memory))
    {outer : Expr → Expr} (outerContext : Context .RV .RV outer) :
    Estep S ge (.ExprState function (outer expression) k env memory) E0
      (.ExprState function (outer expression') k env memory) := by
  cases step with
  | step_lred inner _ redex _ _ _ redex' _ headRed innerContext =>
      exact .step_lred (fun x => outer (inner x)) function redex k env memory
        redex' memory headRed
          (Cstrategy.Context.compose outerContext innerContext)
  | step_rred inner _ redex _ _ _ _ redex' _ headRed innerContext =>
      exact .step_rred (fun x => outer (inner x)) function redex k env memory
        E0 redex' memory headRed
          (Cstrategy.Context.compose outerContext innerContext)

/-- Any two silent, memory-preserving expression transitions commute when
placed in the two operands of a binary operation. -/
theorem binop_estep_diamond
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {op : BinaryOperation}
    {left left' right right' : Expr} {ty : CType}
    (leftStep : Estep S ge (.ExprState function left k env memory) E0
      (.ExprState function left' k env memory))
    (rightStep : Estep S ge (.ExprState function right k env memory) E0
      (.ExprState function right' k env memory)) :
    ∃ common,
      Estep S ge
          (.ExprState function (.Ebinop op left right ty) k env memory) E0
          (.ExprState function (.Ebinop op left' right ty) k env memory) ∧
      Estep S ge
          (.ExprState function (.Ebinop op left right ty) k env memory) E0
          (.ExprState function (.Ebinop op left right' ty) k env memory) ∧
      Estep S ge (.ExprState function (.Ebinop op left' right ty) k env memory)
          E0 common ∧
      Estep S ge (.ExprState function (.Ebinop op left right' ty) k env memory)
          E0 common := by
  refine ⟨.ExprState function (.Ebinop op left' right' ty) k env memory,
    estep_expr_context leftStep
      (.ctx_binop_left .RV (fun x => x) op right ty (.ctx_top .RV)),
    estep_expr_context rightStep
      (.ctx_binop_right .RV (fun x => x) op left ty (.ctx_top .RV)),
    estep_expr_context rightStep
      (.ctx_binop_right .RV (fun x => x) op left' ty (.ctx_top .RV)),
    estep_expr_context leftStep
      (.ctx_binop_left .RV (fun x => x) op right' ty (.ctx_top .RV))⟩

/-- Head reductions of the two operands of a binary operation form a silent
diamond. -/
theorem binop_rred_diamond
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory memoryLeft memoryRight : Mem}
    {op : BinaryOperation} {left left' right right' : Expr} {ty : CType}
    {leftTrace rightTrace : Trace}
    (leftPure : VerifierWF.EffectFree left)
    (rightPure : VerifierWF.EffectFree right)
    (leftNonvolatile : typeIsVolatile left.typeof = false)
    (rightNonvolatile : typeIsVolatile right.typeof = false)
    (leftRed : Rred S ge left memory leftTrace left' memoryLeft)
    (rightRed : Rred S ge right memory rightTrace right' memoryRight) :
    ∃ common,
      Estep S ge
          (.ExprState function (.Ebinop op left right ty) k env memory) E0
          (.ExprState function (.Ebinop op left' right ty) k env memory) ∧
      Estep S ge
          (.ExprState function (.Ebinop op left right ty) k env memory) E0
          (.ExprState function (.Ebinop op left right' ty) k env memory) ∧
      Estep S ge (.ExprState function (.Ebinop op left' right ty) k env memory)
          E0 common ∧
      Estep S ge (.ExprState function (.Ebinop op left right' ty) k env memory)
          E0 common := by
  obtain ⟨leftSilent, leftMemory⟩ :=
    PureCsem.effectFree_rred_silent_memory leftPure leftNonvolatile leftRed
  obtain ⟨rightSilent, rightMemory⟩ :=
    PureCsem.effectFree_rred_silent_memory rightPure rightNonvolatile rightRed
  subst leftTrace
  subst rightTrace
  subst memoryLeft
  subst memoryRight
  refine ⟨.ExprState function (.Ebinop op left' right' ty) k env memory, ?_, ?_, ?_, ?_⟩
  · exact .step_rred (fun x => .Ebinop op x right ty) function left k env
      memory E0 left' memory leftRed
      (.ctx_binop_left .RV (fun x => x) op right ty (.ctx_top .RV))
  · exact .step_rred (fun x => .Ebinop op left x ty) function right k env
      memory E0 right' memory rightRed
      (.ctx_binop_right .RV (fun x => x) op left ty (.ctx_top .RV))
  · exact .step_rred (fun x => .Ebinop op left' x ty) function right k env
      memory E0 right' memory rightRed
      (.ctx_binop_right .RV (fun x => x) op left' ty (.ctx_top .RV))
  · exact .step_rred (fun x => .Ebinop op x right' ty) function left k env
      memory E0 left' memory leftRed
      (.ctx_binop_left .RV (fun x => x) op right' ty (.ctx_top .RV))

/-- Forming an assignment l-value commutes with a pure head reduction of the
right-hand side. -/
theorem assign_lred_rred_diamond
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory memoryLeft memoryRight : Mem}
    {left left' right right' : Expr} {ty : CType} {rightTrace : Trace}
    (rightPure : VerifierWF.EffectFree right)
    (rightNonvolatile : typeIsVolatile right.typeof = false)
    (leftRed : Lred ge env left memory left' memoryLeft)
    (rightRed : Rred S ge right memory rightTrace right' memoryRight) :
    ∃ common,
      Estep S ge
          (.ExprState function (.Eassign left right ty) k env memory) E0
          (.ExprState function (.Eassign left' right ty) k env memory) ∧
      Estep S ge
          (.ExprState function (.Eassign left right ty) k env memory) E0
          (.ExprState function (.Eassign left right' ty) k env memory) ∧
      Estep S ge (.ExprState function (.Eassign left' right ty) k env memory)
          E0 common ∧
      Estep S ge (.ExprState function (.Eassign left right' ty) k env memory)
          E0 common := by
  have leftMemory := PureCsem.lred_memory_unchanged leftRed
  obtain ⟨rightSilent, rightMemory⟩ :=
    PureCsem.effectFree_rred_silent_memory rightPure rightNonvolatile rightRed
  subst rightTrace
  subst memoryRight
  subst memoryLeft
  refine ⟨.ExprState function (.Eassign left' right' ty) k env memory, ?_, ?_, ?_, ?_⟩
  · exact .step_lred (fun x => .Eassign x right ty) function left k env
      memory left' memory leftRed
      (.ctx_assign_left .LV (fun x => x) right ty (.ctx_top .LV))
  · exact .step_rred (fun x => .Eassign left x ty) function right k env
      memory E0 right' memory rightRed
      (.ctx_assign_right .RV (fun x => x) left ty (.ctx_top .RV))
  · exact .step_rred (fun x => .Eassign left' x ty) function right k env
      memory E0 right' memory rightRed
      (.ctx_assign_right .RV (fun x => x) left' ty (.ctx_top .RV))
  · exact .step_lred (fun x => .Eassign x right' ty) function left k env
      memory left' memory leftRed
      (.ctx_assign_left .LV (fun x => x) right' ty (.ctx_top .LV))

/-- The same l-value/r-value diamond for compound assignment. -/
theorem assignop_lred_rred_diamond
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory memoryLeft memoryRight : Mem}
    {op : BinaryOperation} {left left' right right' : Expr}
    {resultTy ty : CType} {rightTrace : Trace}
    (rightPure : VerifierWF.EffectFree right)
    (rightNonvolatile : typeIsVolatile right.typeof = false)
    (leftRed : Lred ge env left memory left' memoryLeft)
    (rightRed : Rred S ge right memory rightTrace right' memoryRight) :
    ∃ common,
      Estep S ge
          (.ExprState function (.Eassignop op left right resultTy ty) k env memory) E0
          (.ExprState function (.Eassignop op left' right resultTy ty) k env memory) ∧
      Estep S ge
          (.ExprState function (.Eassignop op left right resultTy ty) k env memory) E0
          (.ExprState function (.Eassignop op left right' resultTy ty) k env memory) ∧
      Estep S ge
          (.ExprState function (.Eassignop op left' right resultTy ty) k env memory)
          E0 common ∧
      Estep S ge
          (.ExprState function (.Eassignop op left right' resultTy ty) k env memory)
          E0 common := by
  have leftMemory := PureCsem.lred_memory_unchanged leftRed
  obtain ⟨rightSilent, rightMemory⟩ :=
    PureCsem.effectFree_rred_silent_memory rightPure rightNonvolatile rightRed
  subst rightTrace
  subst memoryRight
  subst memoryLeft
  refine ⟨.ExprState function (.Eassignop op left' right' resultTy ty) k env memory,
    ?_, ?_, ?_, ?_⟩
  · exact .step_lred (fun x => .Eassignop op x right resultTy ty) function left k env
      memory left' memory leftRed
      (.ctx_assignop_left .LV (fun x => x) op right resultTy ty (.ctx_top .LV))
  · exact .step_rred (fun x => .Eassignop op left x resultTy ty) function right k env
      memory E0 right' memory rightRed
      (.ctx_assignop_right .RV (fun x => x) op left resultTy ty (.ctx_top .RV))
  · exact .step_rred (fun x => .Eassignop op left' x resultTy ty) function right k env
      memory E0 right' memory rightRed
      (.ctx_assignop_right .RV (fun x => x) op left' resultTy ty (.ctx_top .RV))
  · exact .step_lred (fun x => .Eassignop op x right' resultTy ty) function left k env
      memory left' memory leftRed
      (.ctx_assignop_left .LV (fun x => x) op right' resultTy ty (.ctx_top .LV))

/-- Two pure head reductions in distinct builtin arguments commute.  This is
the concrete two-element `Exprlist` case used to bootstrap the general list
permutation lemma. -/
theorem builtin_two_args_rred_diamond
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory memoryLeft memoryRight : Mem} {ef : ExternalFunction}
    {types : List CType} {left left' right right' : Expr} {tail : Exprlist}
    {ty : CType} {leftTrace rightTrace : Trace}
    (leftPure : VerifierWF.EffectFree left)
    (rightPure : VerifierWF.EffectFree right)
    (leftNonvolatile : typeIsVolatile left.typeof = false)
    (rightNonvolatile : typeIsVolatile right.typeof = false)
    (leftRed : Rred S ge left memory leftTrace left' memoryLeft)
    (rightRed : Rred S ge right memory rightTrace right' memoryRight) :
    ∃ common,
      Estep S ge
          (.ExprState function
            (.Ebuiltin ef types (.Econs left (.Econs right tail)) ty) k env memory) E0
          (.ExprState function
            (.Ebuiltin ef types (.Econs left' (.Econs right tail)) ty) k env memory) ∧
      Estep S ge
          (.ExprState function
            (.Ebuiltin ef types (.Econs left (.Econs right tail)) ty) k env memory) E0
          (.ExprState function
            (.Ebuiltin ef types (.Econs left (.Econs right' tail)) ty) k env memory) ∧
      Estep S ge
          (.ExprState function
            (.Ebuiltin ef types (.Econs left' (.Econs right tail)) ty) k env memory)
          E0 common ∧
      Estep S ge
          (.ExprState function
            (.Ebuiltin ef types (.Econs left (.Econs right' tail)) ty) k env memory)
          E0 common := by
  obtain ⟨leftSilent, leftMemory⟩ :=
    PureCsem.effectFree_rred_silent_memory leftPure leftNonvolatile leftRed
  obtain ⟨rightSilent, rightMemory⟩ :=
    PureCsem.effectFree_rred_silent_memory rightPure rightNonvolatile rightRed
  subst leftTrace
  subst rightTrace
  subst memoryLeft
  subst memoryRight
  refine ⟨.ExprState function
    (.Ebuiltin ef types (.Econs left' (.Econs right' tail)) ty) k env memory,
    ?_, ?_, ?_, ?_⟩
  · exact .step_rred
      (fun x => .Ebuiltin ef types (.Econs x (.Econs right tail)) ty)
      function left k env memory E0 left' memory leftRed
      (.ctx_builtin .RV (fun x => .Econs x (.Econs right tail)) ef types ty
        (.ctx_list_head .RV (fun x => x) (.Econs right tail) (.ctx_top .RV)))
  · exact .step_rred
      (fun x => .Ebuiltin ef types (.Econs left (.Econs x tail)) ty)
      function right k env memory E0 right' memory rightRed
      (.ctx_builtin .RV (fun x => .Econs left (.Econs x tail)) ef types ty
        (.ctx_list_tail .RV (fun x => .Econs x tail) left
          (.ctx_list_head .RV (fun x => x) tail (.ctx_top .RV))))
  · exact .step_rred
      (fun x => .Ebuiltin ef types (.Econs left' (.Econs x tail)) ty)
      function right k env memory E0 right' memory rightRed
      (.ctx_builtin .RV (fun x => .Econs left' (.Econs x tail)) ef types ty
        (.ctx_list_tail .RV (fun x => .Econs x tail) left'
          (.ctx_list_head .RV (fun x => x) tail (.ctx_top .RV))))
  · exact .step_rred
      (fun x => .Ebuiltin ef types (.Econs x (.Econs right' tail)) ty)
      function left k env memory E0 left' memory leftRed
      (.ctx_builtin .RV (fun x => .Econs x (.Econs right' tail)) ef types ty
        (.ctx_list_head .RV (fun x => x) (.Econs right' tail) (.ctx_top .RV)))

end PureCommutation
end SafeCompCert
