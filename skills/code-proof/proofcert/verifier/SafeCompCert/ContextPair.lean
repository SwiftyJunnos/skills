/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.EstepClassification

/-!
# Relative positions of two Csem expression contexts

Raw `Context` values contain functions, so comparing them by function equality
is not a useful basis for the standardization proof.  This file instead
classifies *applications* of two contexts.  Its constructors make equality of
the two filled expressions definitional and distinguish equal, nested, and
disjoint foci.

The disjoint relation covers every branching point at which C leaves order
unspecified: binary operations, assignments, compound assignments, the
callee/arguments of calls, and distinct call or builtin arguments.  Unary and
sequenced constructors are handled by the common-context lifting constructor.
-/

namespace SafeCompCert
namespace ContextPair

open CompCert

/-- A structurally exposed `Contextlist`.  Keeping this small zipper separate
from the mutually inductive `Context` recursor makes induction on an argument
position straightforward. -/
inductive ListApplication (kind : Kind) : (Expr → Exprlist) → Prop where
  | head (context : Expr → Expr) (tail : Exprlist) :
      Context kind .RV context →
      ListApplication kind (fun x => .Econs (context x) tail)
  | tail (head : Expr) (context : Expr → Exprlist) :
      ListApplication kind context →
      ListApplication kind (fun x => .Econs head (context x))

namespace ListApplication

theorem toContextlist {kind : Kind} {context : Expr → Exprlist}
    (h : ListApplication kind context) : Contextlist kind context := by
  induction h with
  | head context tail proof => exact .ctx_list_head kind context tail proof
  | tail head context _ ih => exact .ctx_list_tail kind context head ih

/-- Every Csem list context has the structurally inductive zipper view used
in this file. -/
theorem ofContextlist {kind : Kind} {context : Expr → Exprlist}
    (h : Contextlist kind context) : ListApplication kind context := by
  induction h using Contextlist.rec
    (motive_1 := fun (_ : Kind) (_ : Expr → Expr) (_ : Context kind _ _) => True) with
  | ctx_list_head context tail proof => exact .head context tail proof
  | ctx_list_tail context head proof ih => exact .tail head context ih
  | ctx_top | ctx_deref | ctx_field | ctx_rvalof | ctx_addrof | ctx_unop
  | ctx_binop_left | ctx_binop_right | ctx_cast | ctx_seqand | ctx_seqor
  | ctx_condition | ctx_assign_left | ctx_assign_right | ctx_assignop_left
  | ctx_assignop_right | ctx_postincr | ctx_call_left | ctx_call_right
  | ctx_builtin | ctx_comma | ctx_paren => trivial

end ListApplication

/-- Two context applications focused at distinct positions of one expression
list. -/
inductive DisjointListApplications :
    {leftKind rightKind : Kind} →
    (Expr → Exprlist) → Expr → (Expr → Exprlist) → Expr → Prop where
  | headTail
      {leftKind rightKind : Kind} {leftContext : Expr → Expr}
      {rightContext : Expr → Exprlist} {leftHole rightHole : Expr}
      (leftProof : Context leftKind .RV leftContext)
      (rightProof : ListApplication rightKind rightContext) :
      @DisjointListApplications leftKind rightKind
        (fun x => .Econs (leftContext x) (rightContext rightHole)) leftHole
        (fun x => .Econs (leftContext leftHole) (rightContext x)) rightHole
  | tailHead
      {leftKind rightKind : Kind} {leftContext : Expr → Exprlist}
      {rightContext : Expr → Expr} {leftHole rightHole : Expr}
      (leftProof : ListApplication leftKind leftContext)
      (rightProof : Context rightKind .RV rightContext) :
      @DisjointListApplications leftKind rightKind
        (fun x => .Econs (rightContext rightHole) (leftContext x)) leftHole
        (fun x => .Econs (rightContext x) (leftContext leftHole)) rightHole
  | inTail
      {leftKind rightKind : Kind} (head : Expr)
      {leftContext rightContext : Expr → Exprlist}
      {leftHole rightHole : Expr}
      (rest : @DisjointListApplications leftKind rightKind
        leftContext leftHole rightContext rightHole) :
      @DisjointListApplications leftKind rightKind
        (fun x => .Econs head (leftContext x)) leftHole
        (fun x => .Econs head (rightContext x)) rightHole

namespace DisjointListApplications

theorem plug_eq
    {leftKind rightKind : Kind} {leftContext rightContext : Expr → Exprlist}
    {leftHole rightHole : Expr}
    (h : @DisjointListApplications leftKind rightKind
      leftContext leftHole rightContext rightHole) :
    leftContext leftHole = rightContext rightHole := by
  induction h with
  | headTail | tailHead => rfl
  | inTail head _ ih => simp [ih]

/-- The two functions carried by a disjoint list application are genuine
`Contextlist`s with the advertised hole kinds. -/
theorem contextProofs
    {leftKind rightKind : Kind} {leftContext rightContext : Expr → Exprlist}
    {leftHole rightHole : Expr}
    (h : @DisjointListApplications leftKind rightKind
      leftContext leftHole rightContext rightHole) :
    Contextlist leftKind leftContext ∧ Contextlist rightKind rightContext := by
  induction h with
  | headTail leftProof rightProof =>
      exact ⟨.ctx_list_head _ _ _ leftProof,
        .ctx_list_tail _ _ _ rightProof.toContextlist⟩
  | tailHead leftProof rightProof =>
      exact ⟨.ctx_list_tail _ _ _ leftProof.toContextlist,
        .ctx_list_head _ _ _ rightProof⟩
  | inTail head _ ih =>
      exact ⟨.ctx_list_tail _ _ head ih.1, .ctx_list_tail _ _ head ih.2⟩

/-- Turn either focused list context into `SilentExprListStep`. -/
theorem focusedStep
    {S : ExtSpec} {ge : CGenv} {env : CEnv} {memory : Mem}
    {kind : Kind} {context : Expr → Exprlist} {before after : Expr}
    (hcontext : ListApplication kind context)
    (hstep : PureCommutation.SilentExprStep
      S ge env memory kind before after) :
    PureCommutation.SilentExprListStep S ge env memory
      (context before) (context after) := by
  induction hcontext with
  | head context tail contextProof =>
      exact .atHead tail (hstep.lift contextProof)
  | tail head context contextProof ih =>
      exact .inTail head ih

/-- Disjoint list-context applications produce the corresponding four-edge
list diamond for any silent reductions at their holes. -/
theorem toSilentDiamond
    {S : ExtSpec} {ge : CGenv} {env : CEnv} {memory : Mem}
    {leftKind rightKind : Kind} {leftContext rightContext : Expr → Exprlist}
    {leftHole leftAfter rightHole rightAfter : Expr}
    (positions : @DisjointListApplications leftKind rightKind
      leftContext leftHole rightContext rightHole)
    (leftStep : PureCommutation.SilentExprStep
      S ge env memory leftKind leftHole leftAfter)
    (rightStep : PureCommutation.SilentExprStep
      S ge env memory rightKind rightHole rightAfter) :
    ∃ common, PureCommutation.DisjointSilentExprListSteps S ge env memory
      (leftContext leftHole) (leftContext leftAfter)
      (rightContext rightAfter) common := by
  induction positions with
  | headTail leftProof rightProof =>
      exact ⟨_, .headTail (leftStep.lift leftProof)
        (focusedStep rightProof rightStep)⟩
  | tailHead leftProof rightProof =>
      exact ⟨_, .tailHead (rightStep.lift rightProof)
        (focusedStep leftProof leftStep)⟩
  | inTail head rest ih =>
      obtain ⟨common, diamond⟩ := ih leftStep rightStep
      exact ⟨.Econs head common, .inTail head diamond⟩

end DisjointListApplications

/-- Two expression-context applications whose holes occur in distinct
unordered subexpressions.  All contexts produced by this relation end at
rvalue kind and produce definitionally the same filled expression. -/
inductive DisjointApplications :
    {leftKind rightKind : Kind} →
    (Expr → Expr) → Expr → (Expr → Expr) → Expr → Prop where
  | binop
      {leftKind rightKind : Kind} {leftContext rightContext : Expr → Expr}
      {leftHole rightHole : Expr} (op : BinaryOperation) (ty : CType)
      (leftProof : Context leftKind .RV leftContext)
      (rightProof : Context rightKind .RV rightContext) :
      @DisjointApplications leftKind rightKind
        (fun x => .Ebinop op (leftContext x) (rightContext rightHole) ty) leftHole
        (fun x => .Ebinop op (leftContext leftHole) (rightContext x) ty) rightHole
  | assign
      {leftKind rightKind : Kind} {leftContext rightContext : Expr → Expr}
      {leftHole rightHole : Expr} (ty : CType)
      (leftProof : Context leftKind .LV leftContext)
      (rightProof : Context rightKind .RV rightContext) :
      @DisjointApplications leftKind rightKind
        (fun x => .Eassign (leftContext x) (rightContext rightHole) ty) leftHole
        (fun x => .Eassign (leftContext leftHole) (rightContext x) ty) rightHole
  | assignop
      {leftKind rightKind : Kind} {leftContext rightContext : Expr → Expr}
      {leftHole rightHole : Expr} (op : BinaryOperation) (resultTy ty : CType)
      (leftProof : Context leftKind .LV leftContext)
      (rightProof : Context rightKind .RV rightContext) :
      @DisjointApplications leftKind rightKind
        (fun x => .Eassignop op (leftContext x) (rightContext rightHole)
          resultTy ty) leftHole
        (fun x => .Eassignop op (leftContext leftHole) (rightContext x)
          resultTy ty) rightHole
  | callCalleeArgs
      {leftKind rightKind : Kind} {calleeContext : Expr → Expr}
      {argsContext : Expr → Exprlist} {leftHole rightHole : Expr}
      (ty : CType) (calleeProof : Context leftKind .RV calleeContext)
      (argsProof : ListApplication rightKind argsContext) :
      @DisjointApplications leftKind rightKind
        (fun x => .Ecall (calleeContext x) (argsContext rightHole) ty) leftHole
        (fun x => .Ecall (calleeContext leftHole) (argsContext x) ty) rightHole
  | callArgs
      {leftKind rightKind : Kind} {leftContext rightContext : Expr → Exprlist}
      {leftHole rightHole : Expr} (callee : Expr) (ty : CType)
      (positions : @DisjointListApplications leftKind rightKind
        leftContext leftHole rightContext rightHole) :
      @DisjointApplications leftKind rightKind
        (fun x => .Ecall callee (leftContext x) ty) leftHole
        (fun x => .Ecall callee (rightContext x) ty) rightHole
  | builtinArgs
      {leftKind rightKind : Kind} {leftContext rightContext : Expr → Exprlist}
      {leftHole rightHole : Expr} (ef : ExternalFunction)
      (types : List CType) (ty : CType)
      (positions : @DisjointListApplications leftKind rightKind
        leftContext leftHole rightContext rightHole) :
      @DisjointApplications leftKind rightKind
        (fun x => .Ebuiltin ef types (leftContext x) ty) leftHole
        (fun x => .Ebuiltin ef types (rightContext x) ty) rightHole

namespace DisjointApplications

/-- Both context applications represented by a disjoint witness reconstruct
the same complete expression. -/
theorem plug_eq
    {leftKind rightKind : Kind} {leftContext rightContext : Expr → Expr}
    {leftHole rightHole : Expr}
    (h : @DisjointApplications leftKind rightKind
      leftContext leftHole rightContext rightHole) :
    leftContext leftHole = rightContext rightHole := by
  induction h with
  | binop | assign | assignop | callCalleeArgs => rfl
  | callArgs _ _ positions => simp [positions.plug_eq]
  | builtinArgs _ _ _ positions => simp [positions.plug_eq]

/-- Both functions represented by a disjoint application are genuine Csem
contexts ending at rvalue kind. -/
theorem contextProofs
    {leftKind rightKind : Kind} {leftContext rightContext : Expr → Expr}
    {leftHole rightHole : Expr}
    (h : @DisjointApplications leftKind rightKind
      leftContext leftHole rightContext rightHole) :
    Context leftKind .RV leftContext ∧ Context rightKind .RV rightContext := by
  cases h with
  | binop op ty leftProof rightProof =>
      exact ⟨.ctx_binop_left _ _ op _ ty leftProof,
        .ctx_binop_right _ _ op _ ty rightProof⟩
  | assign ty leftProof rightProof =>
      exact ⟨.ctx_assign_left _ _ _ ty leftProof,
        .ctx_assign_right _ _ _ ty rightProof⟩
  | assignop op resultTy ty leftProof rightProof =>
      exact ⟨.ctx_assignop_left _ _ op _ resultTy ty leftProof,
        .ctx_assignop_right _ _ op _ resultTy ty rightProof⟩
  | callCalleeArgs ty calleeProof argsProof =>
      exact ⟨.ctx_call_left _ _ _ ty calleeProof,
        .ctx_call_right _ _ _ ty argsProof.toContextlist⟩
  | callArgs callee ty positions =>
      exact ⟨.ctx_call_right _ _ callee ty positions.contextProofs.1,
        .ctx_call_right _ _ callee ty positions.contextProofs.2⟩
  | builtinArgs ef types ty positions =>
      exact ⟨.ctx_builtin _ _ ef types ty positions.contextProofs.1,
        .ctx_builtin _ _ ef types ty positions.contextProofs.2⟩

/-- The direct four-edge Csem diamond associated with disjoint applications
at their first branching constructor.  A surrounding common context is
recorded separately by `Shape.under`. -/
theorem diamond
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {leftKind rightKind : Kind}
    {leftContext rightContext : Expr → Expr} {leftHole rightHole : Expr}
    (positions : @DisjointApplications leftKind rightKind
      leftContext leftHole rightContext rightHole)
    {leftAfter rightAfter : Expr}
    (leftStep : PureCommutation.SilentExprStep
      S ge env memory leftKind leftHole leftAfter)
    (rightStep : PureCommutation.SilentExprStep
      S ge env memory rightKind rightHole rightAfter) :
    ∃ common : CState,
      Estep S ge (.ExprState function (leftContext leftHole) k env memory) E0
        (.ExprState function (leftContext leftAfter) k env memory) ∧
      Estep S ge (.ExprState function (leftContext leftHole) k env memory) E0
        (.ExprState function (rightContext rightAfter) k env memory) ∧
      Estep S ge (.ExprState function (leftContext leftAfter) k env memory) E0
        common ∧
      Estep S ge (.ExprState function (rightContext rightAfter) k env memory) E0
        common := by
  induction positions with
  | binop op ty leftProof rightProof =>
      exact PureCommutation.binop_silent_diamond (function := function) (k := k)
        (leftStep.lift leftProof) (rightStep.lift rightProof)
  | assign ty leftProof rightProof =>
      exact PureCommutation.assign_silent_diamond (function := function) (k := k)
        (leftStep.lift leftProof) (rightStep.lift rightProof)
  | assignop op resultTy ty leftProof rightProof =>
      exact PureCommutation.assignop_silent_diamond (function := function) (k := k)
        (leftStep.lift leftProof) (rightStep.lift rightProof)
  | callCalleeArgs ty calleeProof argsProof =>
      let calleeStep := leftStep.lift calleeProof
      let argStep := DisjointListApplications.focusedStep argsProof rightStep
      refine ⟨.ExprState function (.Ecall _ _ ty) k env memory,
        (calleeStep.lift
          (.ctx_call_left .RV (fun x => x) _ ty (.ctx_top .RV))).toEstep
            function k,
        argStep.toCallEstep function k _ ty,
        argStep.toCallEstep function k _ ty,
        (calleeStep.lift
          (.ctx_call_left .RV (fun x => x) _ ty (.ctx_top .RV))).toEstep
            function k⟩
  | callArgs callee ty listPositions =>
      obtain ⟨common, listDiamond⟩ :=
        listPositions.toSilentDiamond leftStep rightStep
      obtain ⟨sourceLeft, sourceRight, leftCommon, rightCommon⟩ :=
        listDiamond.callDiamond function k callee ty
      exact ⟨.ExprState function (.Ecall callee common ty) k env memory,
        sourceLeft, sourceRight,
        leftCommon, rightCommon⟩
  | builtinArgs ef types ty listPositions =>
      obtain ⟨common, listDiamond⟩ :=
        listPositions.toSilentDiamond leftStep rightStep
      obtain ⟨sourceLeft, sourceRight, leftCommon, rightCommon⟩ :=
        listDiamond.builtinDiamond function k ef types ty
      exact ⟨.ExprState function (.Ebuiltin ef types common ty) k env memory,
        sourceLeft, sourceRight,
        leftCommon, rightCommon⟩

/-- Every disjoint context pair gives the corresponding `PairClassification`
joinable branch for silent reductions at its two holes. -/
theorem classify
    {S : ExtSpec} {ge : CGenv} {function : Function} {k : Cont} {env : CEnv}
    {memory : Mem} {leftKind rightKind : Kind}
    {leftContext rightContext : Expr → Expr} {leftHole rightHole : Expr}
    (positions : @DisjointApplications leftKind rightKind
      leftContext leftHole rightContext rightHole)
    {leftAfter rightAfter : Expr}
    (leftStep : PureCommutation.SilentExprStep
      S ge env memory leftKind leftHole leftAfter)
    (rightStep : PureCommutation.SilentExprStep
      S ge env memory rightKind rightHole rightAfter) :
    EstepClassification.PairClassification S ge
      (.ExprState function (leftContext leftHole) k env memory) E0
      (.ExprState function (leftContext leftAfter) k env memory) E0
      (.ExprState function (rightContext rightAfter) k env memory) := by
  obtain ⟨common, sourceLeft, sourceRight, leftCommon, rightCommon⟩ :=
    positions.diamond leftStep rightStep
  exact .joinable sourceLeft sourceRight (by simp) (by simp) rfl
    (LocalConfluence.joinable_of_steps leftCommon rightCommon)
end DisjointApplications

/-- Trichotomy witness for two context applications.  `same` and the two
nested constructors cover comparable focus paths; `disjoint` covers the
unordered branching constructors above. -/
inductive Shape :
    (targetKind : Kind) → {leftKind rightKind : Kind} →
    (Expr → Expr) → Expr → (Expr → Expr) → Expr → Prop where
  | same {targetKind kind : Kind} (context : Expr → Expr) (hole : Expr)
      (proof : Context kind targetKind context) :
      @Shape targetKind kind kind context hole context hole
  | leftNested
      {targetKind leftKind middleKind : Kind}
      (outer inner : Expr → Expr) (hole : Expr)
      (outerProof : Context middleKind targetKind outer)
      (innerProof : Context leftKind middleKind inner) :
      @Shape targetKind leftKind middleKind
        (fun x => outer (inner x)) hole outer (inner hole)
  | rightNested
      {targetKind rightKind middleKind : Kind}
      (outer inner : Expr → Expr) (hole : Expr)
      (outerProof : Context middleKind targetKind outer)
      (innerProof : Context rightKind middleKind inner) :
      @Shape targetKind middleKind rightKind
        outer (inner hole) (fun x => outer (inner x)) hole
  | disjoint
      {leftKind rightKind : Kind} {leftContext rightContext : Expr → Expr}
      {leftHole rightHole : Expr} :
      @DisjointApplications leftKind rightKind
        leftContext leftHole rightContext rightHole →
      @Shape .RV leftKind rightKind
        leftContext leftHole rightContext rightHole
  | under
      {targetKind middleKind leftKind rightKind : Kind}
      {leftContext rightContext outer : Expr → Expr}
      {leftHole rightHole : Expr}
      (outerProof : Context middleKind targetKind outer)
      (inner : @Shape middleKind leftKind rightKind
        leftContext leftHole rightContext rightHole) :
      @Shape targetKind leftKind rightKind
        (fun x => outer (leftContext x)) leftHole
        (fun x => outer (rightContext x)) rightHole
  | swap
      {targetKind leftKind rightKind : Kind}
      {leftContext rightContext : Expr → Expr}
      {leftHole rightHole : Expr}
      (inner : @Shape targetKind rightKind leftKind
        rightContext rightHole leftContext leftHole) :
      @Shape targetKind leftKind rightKind
        leftContext leftHole rightContext rightHole

theorem Shape.plug_eq
    {targetKind leftKind rightKind : Kind}
    {leftContext rightContext : Expr → Expr}
    {leftHole rightHole : Expr}
    (h : @Shape targetKind leftKind rightKind
      leftContext leftHole rightContext rightHole) :
    leftContext leftHole = rightContext rightHole := by
  induction h with
  | same | leftNested | rightNested => rfl
  | disjoint positions => exact positions.plug_eq
  | under outerProof inner ih => simp [ih]
  | swap inner ih => exact ih.symm

/-- Both applications in a shape classification carry valid Csem contexts. -/
theorem Shape.contextProofs
    {targetKind leftKind rightKind : Kind}
    {leftContext rightContext : Expr → Expr}
    {leftHole rightHole : Expr}
    (h : @Shape targetKind leftKind rightKind
      leftContext leftHole rightContext rightHole) :
    Context leftKind targetKind leftContext ∧
      Context rightKind targetKind rightContext := by
  induction h with
  | same context hole proof => exact ⟨proof, proof⟩
  | leftNested outer inner hole outerProof innerProof =>
      exact ⟨Cstrategy.Context.compose outerProof innerProof, outerProof⟩
  | rightNested outer inner hole outerProof innerProof =>
      exact ⟨outerProof, Cstrategy.Context.compose outerProof innerProof⟩
  | disjoint positions => exact positions.contextProofs
  | under outerProof inner ih =>
      exact ⟨Cstrategy.Context.compose outerProof ih.1,
        Cstrategy.Context.compose outerProof ih.2⟩
  | swap inner ih => exact ⟨ih.2, ih.1⟩

/-- The corresponding decomposition for two holes in an expression list.
The `under` constructor records that both holes are in the same list element;
`disjoint` records distinct elements. -/
inductive ListShape :
    {leftKind rightKind : Kind} →
    (Expr → Exprlist) → Expr → (Expr → Exprlist) → Expr → Prop where
  | same {kind : Kind} (context : Expr → Exprlist) (hole : Expr)
      (proof : Contextlist kind context) :
      @ListShape kind kind context hole context hole
  | leftNested
      {leftKind middleKind : Kind} (outer : Expr → Exprlist)
      (inner : Expr → Expr) (hole : Expr)
      (outerProof : Contextlist middleKind outer)
      (innerProof : Context leftKind middleKind inner) :
      @ListShape leftKind middleKind
        (fun x => outer (inner x)) hole outer (inner hole)
  | rightNested
      {rightKind middleKind : Kind} (outer : Expr → Exprlist)
      (inner : Expr → Expr) (hole : Expr)
      (outerProof : Contextlist middleKind outer)
      (innerProof : Context rightKind middleKind inner) :
      @ListShape middleKind rightKind
        outer (inner hole) (fun x => outer (inner x)) hole
  | disjoint
      {leftKind rightKind : Kind}
      {leftContext rightContext : Expr → Exprlist}
      {leftHole rightHole : Expr} :
      @DisjointListApplications leftKind rightKind
        leftContext leftHole rightContext rightHole →
      @ListShape leftKind rightKind
        leftContext leftHole rightContext rightHole
  | under
      {leftKind rightKind : Kind}
      {leftContext rightContext : Expr → Expr}
      {outer : Expr → Exprlist} {leftHole rightHole : Expr}
      (outerProof : Contextlist .RV outer)
      (inner : @Shape .RV leftKind rightKind
        leftContext leftHole rightContext rightHole) :
      @ListShape leftKind rightKind
        (fun x => outer (leftContext x)) leftHole
        (fun x => outer (rightContext x)) rightHole

namespace ListShape

theorem plug_eq
    {leftKind rightKind : Kind} {leftContext rightContext : Expr → Exprlist}
    {leftHole rightHole : Expr}
    (h : @ListShape leftKind rightKind
      leftContext leftHole rightContext rightHole) :
    leftContext leftHole = rightContext rightHole := by
  induction h with
  | same | leftNested | rightNested => rfl
  | disjoint positions => exact positions.plug_eq
  | under outerProof inner => simp [inner.plug_eq]

theorem contextProofs
    {leftKind rightKind : Kind} {leftContext rightContext : Expr → Exprlist}
    {leftHole rightHole : Expr}
    (h : @ListShape leftKind rightKind
      leftContext leftHole rightContext rightHole) :
    Contextlist leftKind leftContext ∧ Contextlist rightKind rightContext := by
  induction h with
  | same context hole proof => exact ⟨proof, proof⟩
  | leftNested outer inner hole outerProof innerProof =>
      exact ⟨Cstrategy.Contextlist.compose outerProof innerProof, outerProof⟩
  | rightNested outer inner hole outerProof innerProof =>
      exact ⟨outerProof, Cstrategy.Contextlist.compose outerProof innerProof⟩
  | disjoint positions => exact positions.contextProofs
  | under outerProof inner =>
      exact ⟨Cstrategy.Contextlist.compose outerProof inner.contextProofs.1,
        Cstrategy.Contextlist.compose outerProof inner.contextProofs.2⟩

/-- Prefixing the same expression to both lists preserves their relative
focus shape. -/
theorem cons (head : Expr)
    {leftKind rightKind : Kind} {leftContext rightContext : Expr → Exprlist}
    {leftHole rightHole : Expr}
    (h : @ListShape leftKind rightKind
      leftContext leftHole rightContext rightHole) :
    @ListShape leftKind rightKind
      (fun x => .Econs head (leftContext x)) leftHole
      (fun x => .Econs head (rightContext x)) rightHole := by
  cases h with
  | same context hole proof => exact .same _ _ (.ctx_list_tail _ _ head proof)
  | leftNested outer inner hole outerProof innerProof =>
      exact .leftNested _ inner _ (.ctx_list_tail _ _ head outerProof) innerProof
  | rightNested outer inner hole outerProof innerProof =>
      exact .rightNested _ inner _ (.ctx_list_tail _ _ head outerProof) innerProof
  | disjoint positions => exact .disjoint (.inTail head positions)
  | under outerProof inner =>
      exact .under (.ctx_list_tail _ _ head outerProof) inner

/-- Embed a list decomposition in the argument list of a call. -/
theorem toCall (callee : Expr) (ty : CType)
    {leftKind rightKind : Kind} {leftContext rightContext : Expr → Exprlist}
    {leftHole rightHole : Expr}
    (h : @ListShape leftKind rightKind
      leftContext leftHole rightContext rightHole) :
    @Shape .RV leftKind rightKind
      (fun x => .Ecall callee (leftContext x) ty) leftHole
      (fun x => .Ecall callee (rightContext x) ty) rightHole := by
  cases h with
  | same context hole proof =>
      exact .same _ _ (.ctx_call_right _ _ callee ty proof)
  | leftNested outer inner hole outerProof innerProof =>
      exact .leftNested _ inner _
        (.ctx_call_right _ _ callee ty outerProof) innerProof
  | rightNested outer inner hole outerProof innerProof =>
      exact .rightNested _ inner _
        (.ctx_call_right _ _ callee ty outerProof) innerProof
  | disjoint positions => exact .disjoint (.callArgs callee ty positions)
  | under outerProof inner =>
      exact .under (.ctx_call_right _ _ callee ty outerProof) inner

/-- Embed a list decomposition in the arguments of a builtin. -/
theorem toBuiltin (ef : ExternalFunction) (types : List CType) (ty : CType)
    {leftKind rightKind : Kind} {leftContext rightContext : Expr → Exprlist}
    {leftHole rightHole : Expr}
    (h : @ListShape leftKind rightKind
      leftContext leftHole rightContext rightHole) :
    @Shape .RV leftKind rightKind
      (fun x => .Ebuiltin ef types (leftContext x) ty) leftHole
      (fun x => .Ebuiltin ef types (rightContext x) ty) rightHole := by
  cases h with
  | same context hole proof =>
      exact .same _ _ (.ctx_builtin _ _ ef types ty proof)
  | leftNested outer inner hole outerProof innerProof =>
      exact .leftNested _ inner _
        (.ctx_builtin _ _ ef types ty outerProof) innerProof
  | rightNested outer inner hole outerProof innerProof =>
      exact .rightNested _ inner _
        (.ctx_builtin _ _ ef types ty outerProof) innerProof
  | disjoint positions => exact .disjoint (.builtinArgs ef types ty positions)
  | under outerProof inner =>
      exact .under (.ctx_builtin _ _ ef types ty outerProof) inner

end ListShape

/-- When the left focus is the whole expression, every other focus is the
right-nested case.  This is the first base case of the mutual decomposition. -/
theorem Shape.ofLeftTopGeneral
    {targetKind rightKind : Kind} {rightContext : Expr → Expr}
    {leftHole rightHole : Expr}
    (rightProof : Context rightKind targetKind rightContext)
    (sameExpression : leftHole = rightContext rightHole) :
    @Shape targetKind targetKind rightKind
      (fun x => x) leftHole rightContext rightHole := by
  subst leftHole
  exact .rightNested (fun x => x) rightContext rightHole
    (.ctx_top targetKind) rightProof

/-- Symmetric base case: when the right focus is the whole expression, the
left focus is nested inside it. -/
theorem Shape.ofRightTopGeneral
    {targetKind leftKind : Kind} {leftContext : Expr → Expr}
    {leftHole rightHole : Expr}
    (leftProof : Context leftKind targetKind leftContext)
    (sameExpression : leftContext leftHole = rightHole) :
    @Shape targetKind leftKind targetKind
      leftContext leftHole (fun x => x) rightHole := by
  subst rightHole
  exact .leftNested (fun x => x) leftContext leftHole
    (.ctx_top targetKind) leftProof

theorem Shape.ofLeftTop
    {rightKind : Kind} {rightContext : Expr → Expr}
    {leftHole rightHole : Expr}
    (rightProof : Context rightKind .RV rightContext)
    (sameExpression : leftHole = rightContext rightHole) :
    @Shape .RV .RV rightKind
      (fun x => x) leftHole rightContext rightHole :=
  .ofLeftTopGeneral rightProof sameExpression

theorem Shape.ofRightTop
    {leftKind : Kind} {leftContext : Expr → Expr}
    {leftHole rightHole : Expr}
    (leftProof : Context leftKind .RV leftContext)
    (sameExpression : leftContext leftHole = rightHole) :
    @Shape .RV leftKind .RV
      leftContext leftHole (fun x => x) rightHole :=
  .ofRightTopGeneral leftProof sameExpression

/-- Identical contexts and identical holes are the same-focus case. -/
theorem Shape.ofSame
    {targetKind kind : Kind} {context : Expr → Expr}
    {leftHole rightHole : Expr}
    (proof : Context kind targetKind context) (sameHole : leftHole = rightHole) :
    @Shape targetKind kind kind context leftHole context rightHole := by
  subst rightHole
  exact .same context leftHole proof

/-- Extending one focus by a context gives the left-nested case. -/
theorem Shape.ofLeftExtension
    {leftKind middleKind : Kind} {outer inner : Expr → Expr} {hole : Expr}
    (outerProof : Context middleKind .RV outer)
    (innerProof : Context leftKind middleKind inner) :
    @Shape .RV leftKind middleKind
      (fun x => outer (inner x)) hole outer (inner hole) :=
  .leftNested outer inner hole outerProof innerProof

/-- Extending the other focus gives the right-nested case. -/
theorem Shape.ofRightExtension
    {rightKind middleKind : Kind} {outer inner : Expr → Expr} {hole : Expr}
    (outerProof : Context middleKind .RV outer)
    (innerProof : Context rightKind middleKind inner) :
    @Shape .RV middleKind rightKind
      outer (inner hole) (fun x => outer (inner x)) hole :=
  .rightNested outer inner hole outerProof innerProof

/-- Same-focus, nested-focus, and disjoint-focus applications all have the
same complete source expression.  This is the elimination form consumed by
an exhaustive recursion over a pair of `Context` derivations. -/
theorem decompose_application
    {targetKind leftKind rightKind : Kind}
    {leftContext rightContext : Expr → Expr}
    {leftHole rightHole whole : Expr}
    (shape : @Shape targetKind leftKind rightKind
      leftContext leftHole rightContext rightHole)
    (leftPlug : whole = leftContext leftHole) :
    whole = rightContext rightHole := by
  rw [leftPlug, shape.plug_eq]

/-- Exhaustive syntactic classification of two context applications yielding
the same expression.  This is independent of dynamic well-formedness: the
`NoUnsequencedEffects` hypothesis is needed later to turn a `disjoint` branch
into a commuting reduction diamond, not to locate the two holes. -/
theorem classify_context_application
    {targetKind leftKind rightKind : Kind}
    {leftContext rightContext : Expr → Expr}
    (leftProof : Context leftKind targetKind leftContext)
    (rightProof : Context rightKind targetKind rightContext)
    (leftHole rightHole : Expr)
    (sameExpression : leftContext leftHole = rightContext rightHole) :
    @Shape targetKind leftKind rightKind
      leftContext leftHole rightContext rightHole := by
  revert rightKind rightContext rightProof leftHole rightHole
  apply (@Context.rec leftKind)
    (motive_1 := fun targetKind leftContext _ =>
      ∀ {rightKind : Kind} {rightContext : Expr → Expr},
        Context rightKind targetKind rightContext →
        ∀ leftHole rightHole,
          leftContext leftHole = rightContext rightHole →
          @Shape targetKind leftKind rightKind
            leftContext leftHole rightContext rightHole)
    (motive_2 := fun leftContext _ =>
      ∀ {rightKind : Kind} {rightContext : Expr → Exprlist},
        Contextlist rightKind rightContext →
        ∀ leftHole rightHole,
          leftContext leftHole = rightContext rightHole →
          @ListShape leftKind rightKind
            leftContext leftHole rightContext rightHole)
  case ctx_top =>
      intro rightKind rightContext rightProof leftHole rightHole heq
      exact Shape.ofLeftTopGeneral rightProof heq
  case ctx_deref =>
    intros
    rename_i C ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_deref _ _ ty hC) heq
    | ctx_deref D ty' hD =>
        simp only [Expr.Ederef.injEq] at heq
        obtain ⟨hinner, rfl⟩ := heq
        exact .under (.ctx_deref .RV (fun x => x) ty (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_field => nomatch heq
  case ctx_field =>
    intros
    rename_i C field ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_field _ _ field ty hC) heq
    | ctx_deref => nomatch heq
    | ctx_field D field' ty' hD =>
        simp only [Expr.Efield.injEq] at heq
        obtain ⟨hinner, rfl, rfl⟩ := heq
        exact .under (.ctx_field .RV (fun x => x) field ty (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
  case ctx_rvalof =>
    intros
    rename_i C ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_rvalof _ _ ty hC) heq
    | ctx_rvalof D ty' hD =>
        simp only [Expr.Evalof.injEq] at heq
        obtain ⟨hinner, rfl⟩ := heq
        exact .under (.ctx_rvalof .LV (fun x => x) ty (.ctx_top .LV))
          (ih hD leftHole rightHole hinner)
    | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right | ctx_cast
    | ctx_seqand | ctx_seqor | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_assignop_left | ctx_assignop_right | ctx_postincr
    | ctx_call_left | ctx_call_right | ctx_builtin | ctx_comma | ctx_paren =>
        nomatch heq
  case ctx_addrof =>
    intros
    rename_i C ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_addrof _ _ ty hC) heq
    | ctx_addrof D ty' hD =>
        simp only [Expr.Eaddrof.injEq] at heq
        obtain ⟨hinner, rfl⟩ := heq
        exact .under (.ctx_addrof .LV (fun x => x) ty (.ctx_top .LV))
          (ih hD leftHole rightHole hinner)
    | ctx_rvalof | ctx_unop | ctx_binop_left | ctx_binop_right | ctx_cast
    | ctx_seqand | ctx_seqor | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_assignop_left | ctx_assignop_right | ctx_postincr
    | ctx_call_left | ctx_call_right | ctx_builtin | ctx_comma | ctx_paren =>
        nomatch heq
  case ctx_unop =>
    intros
    rename_i C op ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_unop _ _ op ty hC) heq
    | ctx_unop D op' ty' hD =>
        simp only [Expr.Eunop.injEq] at heq
        obtain ⟨rfl, hinner, rfl⟩ := heq
        exact .under (.ctx_unop .RV (fun x => x) op ty (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_rvalof | ctx_addrof | ctx_binop_left | ctx_binop_right | ctx_cast
    | ctx_seqand | ctx_seqor | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_assignop_left | ctx_assignop_right | ctx_postincr
    | ctx_call_left | ctx_call_right | ctx_builtin | ctx_comma | ctx_paren =>
        nomatch heq
  case ctx_cast =>
    intros
    rename_i C ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_cast _ _ ty hC) heq
    | ctx_cast D ty' hD =>
        simp only [Expr.Ecast.injEq] at heq
        obtain ⟨hinner, rfl⟩ := heq
        exact .under (.ctx_cast .RV (fun x => x) ty (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_seqand | ctx_seqor | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_assignop_left | ctx_assignop_right | ctx_postincr
    | ctx_call_left | ctx_call_right | ctx_builtin | ctx_comma | ctx_paren =>
        nomatch heq
  case ctx_binop_left =>
    intros
    rename_i C op e2 ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_binop_left _ _ op e2 ty hC) heq
    | ctx_binop_left D op' e2' ty' hD =>
        simp only [Expr.Ebinop.injEq] at heq
        obtain ⟨rfl, hinner, rfl, rfl⟩ := heq
        exact .under
          (.ctx_binop_left .RV (fun x => x) op e2 ty (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_binop_right D op' e1' ty' hD =>
        simp only [Expr.Ebinop.injEq] at heq
        obtain ⟨rfl, hleft, hright, rfl⟩ := heq
        subst e1'; subst e2
        exact .disjoint (.binop op ty hC hD)
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_cast | ctx_seqand | ctx_seqor
    | ctx_condition | ctx_assign_left | ctx_assign_right | ctx_assignop_left
    | ctx_assignop_right | ctx_postincr | ctx_call_left | ctx_call_right
    | ctx_builtin | ctx_comma | ctx_paren => nomatch heq
  case ctx_binop_right =>
    intros
    rename_i C op e1 ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_binop_right _ _ op e1 ty hC) heq
    | ctx_binop_left D op' e2' ty' hD =>
        simp only [Expr.Ebinop.injEq] at heq
        obtain ⟨rfl, hleft, hright, rfl⟩ := heq
        subst e1; subst e2'
        exact .swap (.disjoint (.binop op ty hD hC))
    | ctx_binop_right D op' e1' ty' hD =>
        simp only [Expr.Ebinop.injEq] at heq
        obtain ⟨rfl, rfl, hinner, rfl⟩ := heq
        exact .under
          (.ctx_binop_right .RV (fun x => x) op e1 ty (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_cast | ctx_seqand | ctx_seqor
    | ctx_condition | ctx_assign_left | ctx_assign_right | ctx_assignop_left
    | ctx_assignop_right | ctx_postincr | ctx_call_left | ctx_call_right
    | ctx_builtin | ctx_comma | ctx_paren => nomatch heq
  case ctx_seqand =>
    intros
    rename_i C r2 ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_seqand _ _ r2 ty hC) heq
    | ctx_seqand D r2' ty' hD =>
        simp only [Expr.Eseqand.injEq] at heq
        obtain ⟨hinner, rfl, rfl⟩ := heq
        exact .under (.ctx_seqand .RV (fun x => x) r2 ty (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_cast | ctx_seqor | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_assignop_left | ctx_assignop_right | ctx_postincr
    | ctx_call_left | ctx_call_right | ctx_builtin | ctx_comma | ctx_paren =>
        nomatch heq
  case ctx_seqor =>
    intros
    rename_i C r2 ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_seqor _ _ r2 ty hC) heq
    | ctx_seqor D r2' ty' hD =>
        simp only [Expr.Eseqor.injEq] at heq
        obtain ⟨hinner, rfl, rfl⟩ := heq
        exact .under (.ctx_seqor .RV (fun x => x) r2 ty (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_cast | ctx_seqand | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_assignop_left | ctx_assignop_right | ctx_postincr
    | ctx_call_left | ctx_call_right | ctx_builtin | ctx_comma | ctx_paren =>
        nomatch heq
  case ctx_condition =>
    intros
    rename_i C r2 r3 ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_condition _ _ r2 r3 ty hC) heq
    | ctx_condition D r2' r3' ty' hD =>
        simp only [Expr.Econdition.injEq] at heq
        obtain ⟨hinner, rfl, rfl, rfl⟩ := heq
        exact .under
          (.ctx_condition .RV (fun x => x) r2 r3 ty (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_cast | ctx_seqand | ctx_seqor | ctx_assign_left
    | ctx_assign_right | ctx_assignop_left | ctx_assignop_right | ctx_postincr
    | ctx_call_left | ctx_call_right | ctx_builtin | ctx_comma | ctx_paren =>
        nomatch heq
  case ctx_assign_left =>
    intros
    rename_i C e2 ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_assign_left _ _ e2 ty hC) heq
    | ctx_assign_left D e2' ty' hD =>
        simp only [Expr.Eassign.injEq] at heq
        obtain ⟨hinner, rfl, rfl⟩ := heq
        exact .under
          (.ctx_assign_left .LV (fun x => x) e2 ty (.ctx_top .LV))
          (ih hD leftHole rightHole hinner)
    | ctx_assign_right D e1' ty' hD =>
        simp only [Expr.Eassign.injEq] at heq
        obtain ⟨hleft, hright, rfl⟩ := heq
        subst e1'; subst e2
        exact .disjoint (.assign ty hC hD)
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_cast | ctx_seqand | ctx_seqor | ctx_condition | ctx_assignop_left
    | ctx_assignop_right | ctx_postincr | ctx_call_left | ctx_call_right
    | ctx_builtin | ctx_comma | ctx_paren => nomatch heq
  case ctx_assign_right =>
    intros
    rename_i C e1 ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_assign_right _ _ e1 ty hC) heq
    | ctx_assign_left D e2' ty' hD =>
        simp only [Expr.Eassign.injEq] at heq
        obtain ⟨hleft, hright, rfl⟩ := heq
        subst e1; subst e2'
        exact .swap (.disjoint (.assign ty hD hC))
    | ctx_assign_right D e1' ty' hD =>
        simp only [Expr.Eassign.injEq] at heq
        obtain ⟨rfl, hinner, rfl⟩ := heq
        exact .under
          (.ctx_assign_right .RV (fun x => x) e1 ty (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_cast | ctx_seqand | ctx_seqor | ctx_condition | ctx_assignop_left
    | ctx_assignop_right | ctx_postincr | ctx_call_left | ctx_call_right
    | ctx_builtin | ctx_comma | ctx_paren => nomatch heq
  case ctx_assignop_left =>
    intros
    rename_i C op e2 resultTy ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top =>
        exact Shape.ofRightTopGeneral
          (.ctx_assignop_left _ _ op e2 resultTy ty hC) heq
    | ctx_assignop_left D op' e2' resultTy' ty' hD =>
        simp only [Expr.Eassignop.injEq] at heq
        obtain ⟨rfl, hinner, rfl, rfl, rfl⟩ := heq
        exact .under
          (.ctx_assignop_left .LV (fun x => x) op e2 resultTy ty
            (.ctx_top .LV))
          (ih hD leftHole rightHole hinner)
    | ctx_assignop_right D op' e1' resultTy' ty' hD =>
        simp only [Expr.Eassignop.injEq] at heq
        obtain ⟨rfl, hleft, hright, rfl, rfl⟩ := heq
        subst e1'; subst e2
        exact .disjoint (.assignop op resultTy ty hC hD)
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_cast | ctx_seqand | ctx_seqor | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_postincr | ctx_call_left | ctx_call_right
    | ctx_builtin | ctx_comma | ctx_paren => nomatch heq
  case ctx_assignop_right =>
    intros
    rename_i C op e1 resultTy ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top =>
        exact Shape.ofRightTopGeneral
          (.ctx_assignop_right _ _ op e1 resultTy ty hC) heq
    | ctx_assignop_left D op' e2' resultTy' ty' hD =>
        simp only [Expr.Eassignop.injEq] at heq
        obtain ⟨rfl, hleft, hright, rfl, rfl⟩ := heq
        subst e1; subst e2'
        exact .swap (.disjoint (.assignop op resultTy ty hD hC))
    | ctx_assignop_right D op' e1' resultTy' ty' hD =>
        simp only [Expr.Eassignop.injEq] at heq
        obtain ⟨rfl, rfl, hinner, rfl, rfl⟩ := heq
        exact .under
          (.ctx_assignop_right .RV (fun x => x) op e1 resultTy ty
            (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_cast | ctx_seqand | ctx_seqor | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_postincr | ctx_call_left | ctx_call_right
    | ctx_builtin | ctx_comma | ctx_paren => nomatch heq
  case ctx_postincr =>
    intros
    rename_i C id ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_postincr _ _ id ty hC) heq
    | ctx_postincr D id' ty' hD =>
        simp only [Expr.Epostincr.injEq] at heq
        obtain ⟨rfl, hinner, rfl⟩ := heq
        exact .under (.ctx_postincr .LV (fun x => x) id ty (.ctx_top .LV))
          (ih hD leftHole rightHole hinner)
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_cast | ctx_seqand | ctx_seqor | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_assignop_left | ctx_assignop_right
    | ctx_call_left | ctx_call_right | ctx_builtin | ctx_comma | ctx_paren =>
        nomatch heq
  case ctx_call_left =>
    intros
    rename_i C args ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_call_left _ _ args ty hC) heq
    | ctx_call_left D args' ty' hD =>
        simp only [Expr.Ecall.injEq] at heq
        obtain ⟨hinner, rfl, rfl⟩ := heq
        exact .under (.ctx_call_left .RV (fun x => x) args ty (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_call_right D callee' ty' hD =>
        simp only [Expr.Ecall.injEq] at heq
        obtain ⟨hcallee, hargs, rfl⟩ := heq
        subst callee'; subst args
        exact .disjoint
          (.callCalleeArgs ty hC (ListApplication.ofContextlist hD))
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_cast | ctx_seqand | ctx_seqor | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_assignop_left | ctx_assignop_right | ctx_postincr
    | ctx_builtin | ctx_comma | ctx_paren => nomatch heq
  case ctx_call_right =>
    intros
    rename_i C callee ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_call_right _ _ callee ty hC) heq
    | ctx_call_left D args' ty' hD =>
        simp only [Expr.Ecall.injEq] at heq
        obtain ⟨hcallee, hargs, rfl⟩ := heq
        subst callee; subst args'
        exact .swap (.disjoint
          (.callCalleeArgs ty hD (ListApplication.ofContextlist hC)))
    | ctx_call_right D callee' ty' hD =>
        simp only [Expr.Ecall.injEq] at heq
        obtain ⟨rfl, hargs, rfl⟩ := heq
        exact (ih hD leftHole rightHole hargs).toCall callee ty
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_cast | ctx_seqand | ctx_seqor | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_assignop_left | ctx_assignop_right | ctx_postincr
    | ctx_builtin | ctx_comma | ctx_paren => nomatch heq
  case ctx_builtin =>
    intros
    rename_i C ef types ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_builtin _ _ ef types ty hC) heq
    | ctx_builtin D ef' types' ty' hD =>
        simp only [Expr.Ebuiltin.injEq] at heq
        obtain ⟨rfl, rfl, hargs, rfl⟩ := heq
        exact (ih hD leftHole rightHole hargs).toBuiltin ef types ty
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_cast | ctx_seqand | ctx_seqor | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_assignop_left | ctx_assignop_right | ctx_postincr
    | ctx_call_left | ctx_call_right | ctx_comma | ctx_paren => nomatch heq
  case ctx_comma =>
    intros
    rename_i C e2 ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_comma _ _ e2 ty hC) heq
    | ctx_comma D e2' ty' hD =>
        simp only [Expr.Ecomma.injEq] at heq
        obtain ⟨hinner, rfl, rfl⟩ := heq
        exact .under (.ctx_comma .RV (fun x => x) e2 ty (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_cast | ctx_seqand | ctx_seqor | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_assignop_left | ctx_assignop_right | ctx_postincr
    | ctx_call_left | ctx_call_right | ctx_builtin | ctx_paren => nomatch heq
  case ctx_paren =>
    intros
    rename_i C tycast ty hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_top => exact Shape.ofRightTopGeneral (.ctx_paren _ _ tycast ty hC) heq
    | ctx_paren D tycast' ty' hD =>
        simp only [Expr.Eparen.injEq] at heq
        obtain ⟨hinner, rfl, rfl⟩ := heq
        exact .under (.ctx_paren .RV (fun x => x) tycast ty (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_rvalof | ctx_addrof | ctx_unop | ctx_binop_left | ctx_binop_right
    | ctx_cast | ctx_seqand | ctx_seqor | ctx_condition | ctx_assign_left
    | ctx_assign_right | ctx_assignop_left | ctx_assignop_right | ctx_postincr
    | ctx_call_left | ctx_call_right | ctx_builtin | ctx_comma => nomatch heq
  case ctx_list_head =>
    intros
    rename_i C tail hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_list_head D tail' hD =>
        simp only [Exprlist.Econs.injEq] at heq
        obtain ⟨hinner, rfl⟩ := heq
        exact .under
          (.ctx_list_head .RV (fun x => x) tail (.ctx_top .RV))
          (ih hD leftHole rightHole hinner)
    | ctx_list_tail D head' hD =>
        simp only [Exprlist.Econs.injEq] at heq
        obtain ⟨hhead, htail⟩ := heq
        subst head'
        subst tail
        exact .disjoint
          (.headTail hC (ListApplication.ofContextlist hD))
  case ctx_list_tail =>
    intros
    rename_i C head hC ih rightKind rightContext hright leftHole rightHole heq
    cases hright with
    | ctx_list_head D tail' hD =>
        simp only [Exprlist.Econs.injEq] at heq
        obtain ⟨hhead, htail⟩ := heq
        subst head
        subst tail'
        exact .disjoint
          (.tailHead (ListApplication.ofContextlist hC) hD)
    | ctx_list_tail D head' hD =>
        simp only [Exprlist.Econs.injEq] at heq
        obtain ⟨rfl, hinner⟩ := heq
        exact (ih hD leftHole rightHole hinner).cons head
  case t => exact leftProof

/-- An `Estep` together with the precise redex and context selected by its
derivation.  Unlike destructing `Estep` at every use site, this packages the
syntactic information consumed by `classify_context_application`. -/
inductive FocusedEstep (S : ExtSpec) (ge : CGenv) :
    CState → Trace → CState →
    (kind : Kind) → (Expr → Expr) → Expr → Prop where
  | lred
      (context : Expr → Expr) (function : Function) (redex : Expr)
      (k : Cont) (env : CEnv) (memory : Mem) (after : Expr) (memory' : Mem)
      (red : Lred ge env redex memory after memory')
      (contextProof : Context .LV .RV context) :
      FocusedEstep S ge
        (.ExprState function (context redex) k env memory) E0
        (.ExprState function (context after) k env memory')
        .LV context redex
  | rred
      (context : Expr → Expr) (function : Function) (redex : Expr)
      (k : Cont) (env : CEnv) (memory : Mem) (trace : Trace)
      (after : Expr) (memory' : Mem)
      (red : Rred S ge redex memory trace after memory')
      (contextProof : Context .RV .RV context) :
      FocusedEstep S ge
        (.ExprState function (context redex) k env memory) trace
        (.ExprState function (context after) k env memory')
        .RV context redex
  | call
      (context : Expr → Expr) (function : Function) (redex : Expr)
      (k : Cont) (env : CEnv) (memory : Mem) (fd : CFundefC)
      (args : List Val) (ty : CType)
      (red : Callred ge redex memory fd args ty)
      (contextProof : Context .RV .RV context) :
      FocusedEstep S ge
        (.ExprState function (context redex) k env memory) E0
        (.Callstate fd args (.Kcall function env context ty k) memory)
        .RV context redex

namespace FocusedEstep

theorem toEstep
    {S : ExtSpec} {ge : CGenv} {source : CState} {trace : Trace}
    {target : CState} {kind : Kind} {context : Expr → Expr} {redex : Expr}
    (h : FocusedEstep S ge source trace target kind context redex) :
    Estep S ge source trace target := by
  cases h with
  | lred context function redex k env memory after memory' red proof =>
      exact .step_lred context function redex k env memory after memory' red proof
  | rred context function redex k env memory trace after memory' red proof =>
      exact .step_rred context function redex k env memory trace after memory' red proof
  | call context function redex k env memory fd args ty red proof =>
      exact .step_call context function redex k env memory fd args ty red proof

end FocusedEstep

/-- A view of an expression step whose source expression is named separately.
The equality field avoids dependent elimination problems when comparing two
steps out of the same state. -/
inductive EstepFocus (S : ExtSpec) (ge : CGenv) (function : Function)
    (whole : Expr) (k : Cont) (env : CEnv) (memory : Mem) :
    Trace → CState → Kind → (Expr → Expr) → Expr → Prop where
  | lred (context : Expr → Expr) (redex after : Expr) (memory' : Mem)
      (plug : whole = context redex)
      (red : Lred ge env redex memory after memory')
      (contextProof : Context .LV .RV context) :
      EstepFocus S ge function whole k env memory E0
        (.ExprState function (context after) k env memory') .LV context redex
  | rred (context : Expr → Expr) (redex : Expr) (trace : Trace)
      (after : Expr) (memory' : Mem) (plug : whole = context redex)
      (red : Rred S ge redex memory trace after memory')
      (contextProof : Context .RV .RV context) :
      EstepFocus S ge function whole k env memory trace
        (.ExprState function (context after) k env memory') .RV context redex
  | call (context : Expr → Expr) (redex : Expr) (fd : CFundefC)
      (args : List Val) (ty : CType) (plug : whole = context redex)
      (red : Callred ge redex memory fd args ty)
      (contextProof : Context .RV .RV context) :
      EstepFocus S ge function whole k env memory E0
        (.Callstate fd args (.Kcall function env context ty k) memory)
        .RV context redex

namespace EstepFocus

theorem toEstep
    {S : ExtSpec} {ge : CGenv} {function : Function} {whole : Expr}
    {k : Cont} {env : CEnv} {memory : Mem} {trace : Trace}
    {target : CState} {kind : Kind} {context : Expr → Expr} {redex : Expr}
    (h : EstepFocus S ge function whole k env memory trace target
      kind context redex) :
    Estep S ge (.ExprState function whole k env memory) trace target := by
  cases h with
  | lred context redex after memory' plug red proof =>
      rw [plug]
      exact .step_lred context function redex k env memory after memory' red proof
  | rred context redex trace after memory' plug red proof =>
      rw [plug]
      exact .step_rred context function redex k env memory trace after memory' red proof
  | call context redex fd args ty plug red proof =>
      rw [plug]
      exact .step_call context function redex k env memory fd args ty red proof

end EstepFocus

theorem estep_focus
    {S : ExtSpec} {ge : CGenv} {function : Function} {whole : Expr}
    {k : Cont} {env : CEnv} {memory : Mem} {trace : Trace} {target : CState}
    (step : Estep S ge (.ExprState function whole k env memory) trace target)
    (notStuck : target ≠ .Stuckstate) :
    ∃ (kind : Kind) (context : Expr → Expr) (redex : Expr),
      EstepFocus S ge function whole k env memory trace target
        kind context redex := by
  cases step with
  | step_lred context function redex k env memory after memory' red proof =>
      exact ⟨.LV, context, redex, .lred context redex after memory' rfl red proof⟩
  | step_rred context function redex k env memory trace after memory' red proof =>
      exact ⟨.RV, context, redex,
        .rred context redex trace after memory' rfl red proof⟩
  | step_call context function redex k env memory fd args ty red proof =>
      exact ⟨.RV, context, redex,
        .call context redex fd args ty rfl red proof⟩
  | step_stuck => exact False.elim (notStuck rfl)

/-- Directly consumable context classification for two non-stuck expression
steps from one state.  The classification is purely syntactic. -/
theorem classify_estep_contexts
    {S : ExtSpec} {ge : CGenv} {function : Function} {whole : Expr}
    {k : Cont} {env : CEnv} {memory : Mem}
    {leftTrace rightTrace : Trace} {leftTarget rightTarget : CState}
    (leftStep : Estep S ge (.ExprState function whole k env memory)
      leftTrace leftTarget)
    (rightStep : Estep S ge (.ExprState function whole k env memory)
      rightTrace rightTarget)
    (leftNotStuck : leftTarget ≠ .Stuckstate)
    (rightNotStuck : rightTarget ≠ .Stuckstate) :
    ∃ (leftKind rightKind : Kind) (leftContext rightContext : Expr → Expr)
        (leftRedex rightRedex : Expr),
      EstepFocus S ge function whole k env memory leftTrace leftTarget
        leftKind leftContext leftRedex ∧
      EstepFocus S ge function whole k env memory rightTrace rightTarget
        rightKind rightContext rightRedex ∧
      @Shape .RV leftKind rightKind
        leftContext leftRedex rightContext rightRedex := by
  obtain ⟨leftKind, leftContext, leftRedex, leftFocus⟩ :=
    estep_focus leftStep leftNotStuck
  obtain ⟨rightKind, rightContext, rightRedex, rightFocus⟩ :=
    estep_focus rightStep rightNotStuck
  have leftProof : Context leftKind .RV leftContext := by
    cases leftFocus <;> assumption
  have rightProof : Context rightKind .RV rightContext := by
    cases rightFocus <;> assumption
  have leftPlug : whole = leftContext leftRedex := by
    cases leftFocus <;> assumption
  have rightPlug : whole = rightContext rightRedex := by
    cases rightFocus <;> assumption
  exact ⟨leftKind, rightKind, leftContext, rightContext, leftRedex, rightRedex,
    leftFocus, rightFocus,
    classify_context_application leftProof rightProof leftRedex rightRedex
      (leftPlug.symm.trans rightPlug)⟩

end ContextPair
end SafeCompCert
