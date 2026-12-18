/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.UnorderedR2

/-!
# Executable R2 unordered-operand check (U0b)

An executable Bool checker for the R2 discipline of `SafeCompCert.UnorderedR2`
(`NoUnseqR2` and its statement / program counterparts), together with its
specification.

* `Scope`, `scopeOf p f`: the static scope of a function body, i.e. its locals
  (parameters and variables, with their declared types) and the global names
  of the program.  `Scope.bound` resolves a variable as the Csem `Evar` rules
  do: a local entry hides a global name.  It coincides with
  `UnorderedR2.BoundS` (`bound_scopeOf_iff`).
* `inertLV` / `inertRV` / `inertK`: Bool counterparts of `InertL` / `Inert` /
  `InertK` (`inertK_iff`).
* `unordOK s ops allEF`: the operands `ops` of an unordered node are
  compatible.  Instead of testing every pair, it checks that all operands are
  effect-free (`allEF`, computed bottom-up by the caller), or that at most one
  operand is not inert.  `unordOK_iff` proves that this is equivalent to the
  pairwise `UnordArgs`; `unord2_iff` is the two-operand case.
* `info s e = (ok, ef)`: one bottom-up pass computing whether `e` passes the
  check (`ok`) and whether it is effect-free (`ef = effectFreeExpr e`,
  `info_snd`).  Computing both at once keeps the check linear in the size of
  the expression (up to the scope lookups of the inert-candidate operands of
  effectful unordered nodes); testing `effectFreeExpr` at every node would
  be quadratic in the depth.
* `checkUnordExpr`, `checkUnordList`, `checkUnordStmt`, `checkUnordLabeled`:
  the checker.  `checkUnordExpr_iff` states that it decides
  `NoUnseqR2 B e` for every binding predicate `B` that `Scope.bound`
  decides; `checkUnordExpr_spec` is the instance `scopeOf p f` / `BoundS p f`.
* `checkUnorderedProgram`: one `unorderedEffect` diagnostic per internal
  function whose body fails the check (naming the function, like
  `VerifierWF.checkWellKinded`; the message, built by `unorderedMessage`,
  names the first failing node and the operand that blocks it: a scalar
  read, a memory read, or a second effect, and points to
  `docs/WF_USER_GUIDE.md`).  `checkUnorderedProgram_spec`: an empty
  result gives `ProgramNoUnseqR2 p`.

This pass is run by `VerifierWF.checkProgram` (last block, after the
identifier-positivity check); `VerifierWF.Wf.noUnseqR2` extracts
`ProgramNoUnseqR2` from an accepted program.  This file therefore only
depends on `UnorderedR2` and the core vocabulary `VerifierWFCore`, not on
`VerifierWF`.
-/

namespace SafeCompCert
namespace VerifierWFUnordered

open CompCert
open VerifierWF
open UnorderedR2
open InertDebt (decays)

/-! ## Static scope -/

/-- Static scope of a function body: locals (with their declared types) and
global names. -/
structure Scope where
  locals : List (Ident × CType)
  globals : List Ident

/-- Names of the locals of a scope. -/
def Scope.localNames (s : Scope) : List Ident := s.locals.map Prod.fst

/-- `Evar x ty` resolves: a local declared with type `ty`, or a name that is
not local and is a global name (locals shadow globals). -/
def Scope.bound (s : Scope) (x : Ident) (ty : CType) : Bool :=
  if s.localNames.contains x then s.locals.contains (x, ty) else s.globals.contains x

/-- The static scope of the body of `f` in `p`. -/
def scopeOf (p : CsyntaxProgram) (f : Function) : Scope :=
  ⟨localVars f, p.progDefs.map Prod.fst⟩

/-! ## Inert operands -/

/-- Bool counterpart of `InertL`. -/
def inertLV (s : Scope) : Expr → Bool
  | .Evar x ty => s.bound x ty
  | .Eloc _ _ .Full _ => true
  | _ => false

/-- Bool counterpart of `Inert`. -/
def inertRV (s : Scope) : Expr → Bool
  | .Eval _ _ | .Esizeof _ _ | .Ealignof _ _ => true
  | .Eaddrof l _ => inertLV s l
  | .Evalof l ty => inertLV s l && decays ty && l.typeof == ty
  | _ => false

/-- Bool counterpart of `InertK`. -/
def inertK (s : Scope) : Kind → Expr → Bool
  | .LV, e => inertLV s e
  | .RV, e => inertRV s e

/-- Number of operands that are not inert. -/
def countNonInert (s : Scope) (ops : List (Kind × Expr)) : Nat :=
  ops.countP fun o => !inertK s o.1 o.2

/-- Compatibility of the operands `ops` of an unordered node, given
`allEF` = "every operand is effect-free": either all operands are effect-free,
or at most one of them is not inert. -/
def unordOK (s : Scope) (ops : List (Kind × Expr)) (allEF : Bool) : Bool :=
  allEF || decide (countNonInert s ops ≤ 1)

/-! ## The checker -/

mutual

/-- `info s e = (ok, ef)`: `ok` iff `e` satisfies the R2 discipline, and
`ef = effectFreeExpr e` (`info_snd`), computed in one bottom-up pass. -/
def info (s : Scope) : Expr → Bool × Bool
  | .Eval _ _ | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ | .Eloc _ _ _ _ => (true, true)
  | .Efield e _ _ | .Evalof e _ | .Ederef e _ | .Eaddrof e _
  | .Eunop _ e _ | .Ecast e _ | .Eparen e _ _ => info s e
  | .Ebinop _ a b _ =>
      let ra := info s a
      let rb := info s b
      (unordOK s [(.RV, a), (.RV, b)] (ra.2 && rb.2) && ra.1 && rb.1, ra.2 && rb.2)
  | .Eseqand a b _ | .Eseqor a b _ | .Ecomma a b _ =>
      let ra := info s a
      let rb := info s b
      (ra.1 && rb.1, ra.2 && rb.2)
  | .Econdition a b c _ =>
      let ra := info s a
      let rb := info s b
      let rc := info s c
      (ra.1 && rb.1 && rc.1, ra.2 && rb.2 && rc.2)
  | .Eassign l r _ =>
      let rl := info s l
      let rr := info s r
      (unordOK s [(.LV, l), (.RV, r)] (rl.2 && rr.2) && rl.1 && rr.1, false)
  | .Eassignop _ l r _ _ =>
      let rl := info s l
      let rr := info s r
      (unordOK s [(.LV, l), (.RV, r)] (rl.2 && rr.2) && rl.1 && rr.1, false)
  | .Epostincr _ l _ =>
      let rl := info s l
      (rl.2 && rl.1, false)
  | .Ecall f args _ =>
      let rf := info s f
      let ra := infoList s args
      (unordOK s ((.RV, f) :: rvOperands args) (rf.2 && ra.2) && rf.1 && ra.1, false)
  | .Ebuiltin _ _ args _ =>
      let ra := infoList s args
      (unordOK s (rvOperands args) ra.2 && ra.1, false)

/-- List counterpart of `info`: `(all ok, effectFreeExprlist)`. -/
def infoList (s : Scope) : Exprlist → Bool × Bool
  | .Enil => (true, true)
  | .Econs e es =>
      let r := info s e
      let rs := infoList s es
      (r.1 && rs.1, r.2 && rs.2)

end

/-- The R2 check of an expression. -/
def checkUnordExpr (s : Scope) (e : Expr) : Bool := (info s e).1

/-- The R2 check of an expression list. -/
def checkUnordList (s : Scope) (es : Exprlist) : Bool := (infoList s es).1

mutual

/-- The R2 check of a statement (structural). -/
def checkUnordStmt (s : Scope) : Statement → Bool
  | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => true
  | .Sdo e => checkUnordExpr s e
  | .Ssequence s₁ s₂ => checkUnordStmt s s₁ && checkUnordStmt s s₂
  | .Sifthenelse c s₁ s₂ => checkUnordExpr s c && checkUnordStmt s s₁ && checkUnordStmt s s₂
  | .Swhile c b | .Sdowhile c b => checkUnordExpr s c && checkUnordStmt s b
  | .Sfor s₁ c s₂ s₃ =>
      checkUnordStmt s s₁ && checkUnordExpr s c && checkUnordStmt s s₂ && checkUnordStmt s s₃
  | .Sreturn none => true
  | .Sreturn (some r) => checkUnordExpr s r
  | .Sswitch c ls => checkUnordExpr s c && checkUnordLabeled s ls
  | .Slabel _ b => checkUnordStmt s b

/-- The R2 check of labeled statements (structural). -/
def checkUnordLabeled (s : Scope) : LabeledStatements → Bool
  | .LSnil => true
  | .LScons _ b ls => checkUnordStmt s b && checkUnordLabeled s ls

end

/-! ## Diagnostic message

The functions below only build the text of the `unorderedEffect` message:
they locate the first failing node of a body and say which operand blocks
it.  They do not influence the verdict (`checkUnorderedProgram` is `[]`
exactly when `checkUnordStmt` holds), so no proof is attached to them. -/

/-- Does `e` read memory through a pointer (a dereference, an array access,
or a field access)? -/
def readsMemory : Expr → Bool
  | .Ederef _ _ | .Efield _ _ _ => true
  | .Evalof e _ | .Eaddrof e _ | .Eunop _ e _ | .Ecast e _ | .Eparen e _ _ => readsMemory e
  | .Ebinop _ a b _ | .Eseqand a b _ | .Eseqor a b _ | .Ecomma a b _ =>
      readsMemory a || readsMemory b
  | .Econdition a b c _ => readsMemory a || readsMemory b || readsMemory c
  | _ => false

/-- Description of the operand that blocks a failing unordered node `ops`
(which has an effectful operand and at least two operands that are not
inert): another effectful operand if there is one ("second effect"),
otherwise a non-inert effect-free operand, which is a read. -/
def blockingOperand (s : Scope) (ops : List (Kind × Expr)) : String :=
  let nonInert := ops.filter fun o => !inertK s o.1 o.2
  let effectful := nonInert.filter fun o => !(info s o.2).2
  if 2 ≤ effectful.length then
    "a second effect (assignment, `++`/`--`, call or builtin)"
  else
    match nonInert.find? fun o => (info s o.2).2 with
    | some (_, e) =>
        if readsMemory e then
          "a memory read (dereference `*p`, array access `a[i]` or field access `p->f`)"
        else "a scalar read (a variable read such as `x`)"
    | none => "another non-inert operand"

/-- Message for a failing unordered node of the given kind. -/
def nodeMessage (node : String) (s : Scope) (ops : List (Kind × Expr)) : String :=
  s!"in {node}, an effect is evaluated in unspecified order next to {blockingOperand s ops}"

mutual

/-- The message for the first node of `e` (operands first) that fails the R2
check, if any. -/
def blockerExpr (s : Scope) : Expr → Option String
  | .Eval _ _ | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ | .Eloc _ _ _ _ => none
  | .Efield e _ _ | .Evalof e _ | .Ederef e _ | .Eaddrof e _
  | .Eunop _ e _ | .Ecast e _ | .Eparen e _ _ => blockerExpr s e
  | .Ebinop _ a b _ =>
      (blockerExpr s a).orElse fun _ => (blockerExpr s b).orElse fun _ =>
        if unordOK s [(.RV, a), (.RV, b)] ((info s a).2 && (info s b).2) then none
        else some (nodeMessage "the operands of a binary operator" s [(.RV, a), (.RV, b)])
  | .Eseqand a b _ | .Eseqor a b _ | .Ecomma a b _ =>
      (blockerExpr s a).orElse fun _ => blockerExpr s b
  | .Econdition a b c _ =>
      (blockerExpr s a).orElse fun _ => (blockerExpr s b).orElse fun _ => blockerExpr s c
  | .Eassign l r _ =>
      (blockerExpr s l).orElse fun _ => (blockerExpr s r).orElse fun _ =>
        if unordOK s [(.LV, l), (.RV, r)] ((info s l).2 && (info s r).2) then none
        else some (nodeMessage "the two sides of an assignment" s [(.LV, l), (.RV, r)])
  | .Eassignop _ l r _ _ =>
      (blockerExpr s l).orElse fun _ => (blockerExpr s r).orElse fun _ =>
        if unordOK s [(.LV, l), (.RV, r)] ((info s l).2 && (info s r).2) then none
        else some (nodeMessage "the two sides of a compound assignment" s
          [(.LV, l), (.RV, r)])
  | .Epostincr _ l _ =>
      (blockerExpr s l).orElse fun _ =>
        if (info s l).2 then none
        else some "the operand of `++`/`--` contains a second effect (assignment, `++`/`--`, call or builtin)"
  | .Ecall f args _ =>
      (blockerExpr s f).orElse fun _ => (blockerList s args).orElse fun _ =>
        if unordOK s ((.RV, f) :: rvOperands args) ((info s f).2 && (infoList s args).2) then
          none
        else some (nodeMessage "the callee and arguments of a call" s
          ((.RV, f) :: rvOperands args))
  | .Ebuiltin _ _ args _ =>
      (blockerList s args).orElse fun _ =>
        if unordOK s (rvOperands args) (infoList s args).2 then none
        else some (nodeMessage "the arguments of a builtin" s (rvOperands args))

/-- List counterpart of `blockerExpr`. -/
def blockerList (s : Scope) : Exprlist → Option String
  | .Enil => none
  | .Econs e es => (blockerExpr s e).orElse fun _ => blockerList s es

end

mutual

/-- The message for the first failing node of a statement, if any. -/
def blockerStmt (s : Scope) : Statement → Option String
  | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => none
  | .Sdo e | .Sreturn (some e) => blockerExpr s e
  | .Ssequence s₁ s₂ => (blockerStmt s s₁).orElse fun _ => blockerStmt s s₂
  | .Sifthenelse c s₁ s₂ =>
      (blockerExpr s c).orElse fun _ => (blockerStmt s s₁).orElse fun _ => blockerStmt s s₂
  | .Swhile c b | .Sdowhile c b => (blockerExpr s c).orElse fun _ => blockerStmt s b
  | .Sfor s₁ c s₂ s₃ =>
      (blockerStmt s s₁).orElse fun _ => (blockerExpr s c).orElse fun _ =>
        (blockerStmt s s₂).orElse fun _ => blockerStmt s s₃
  | .Sswitch c ls => (blockerExpr s c).orElse fun _ => blockerLabeled s ls
  | .Slabel _ b => blockerStmt s b

/-- Labeled-statement counterpart of `blockerStmt`. -/
def blockerLabeled (s : Scope) : LabeledStatements → Option String
  | .LSnil => none
  | .LScons _ b ls => (blockerStmt s b).orElse fun _ => blockerLabeled s ls

end

/-- The text of the `unorderedEffect` diagnostic of function `id` with body
`body`: the first failing node and its blocking operand, and a pointer to
the user guide. -/
def unorderedMessage (s : Scope) (id : Ident) (body : Statement) : String :=
  let what := (blockerStmt s body).getD
    "two operands with unspecified evaluation order are not compatible (an effectful operand next to another effectful or non-inert operand)"
  s!"function {id}: {what}; hoist the effect into a temporary (see docs/WF_USER_GUIDE.md, section `unorderedEffect`)"

/-- Whole-program R2 check: one `unorderedEffect` diagnostic per internal
function whose body fails `checkUnordStmt` in its static scope.  The global
names are computed once (`⟨localVars f, globals⟩` is `scopeOf p f`).  The
message (`unorderedMessage`) names the first failing node and its blocking
operand (a scalar read, a memory read, or a second effect). -/
def checkUnorderedProgram (p : CsyntaxProgram) : List Diagnostic :=
  let globals := p.progDefs.map Prod.fst
  p.progDefs.flatMap fun named =>
    match named.2 with
    | .Gfun (.Internal f) =>
        if checkUnordStmt ⟨localVars f, globals⟩ f.fnBody then []
        else [{ code := .unorderedEffect, path := "defs.body",
                message := unorderedMessage ⟨localVars f, globals⟩ named.1 f.fnBody }]
    | _ => []

/-! ## Specification -/

section Spec

variable {s : Scope} {B : BoundPred}

/-- `Scope.bound` of `scopeOf p f` is exactly the static binding `BoundS p f`. -/
theorem bound_scopeOf_iff {p : CsyntaxProgram} {f : Function} {x : Ident} {ty : CType} :
    (scopeOf p f).bound x ty = true ↔ BoundS p f x ty := by
  unfold Scope.bound scopeOf BoundS Scope.localNames
  by_cases hx : x ∈ (localVars f).map Prod.fst
  · rw [if_pos (by simpa using hx)]
    simp only [List.contains_eq_mem, decide_eq_true_eq]
    constructor
    · intro h; exact .inl h
    · rintro (h | ⟨hn, _⟩)
      · exact h
      · exact absurd hx hn
  · rw [if_neg (by simpa using hx)]
    simp only [List.contains_eq_mem, decide_eq_true_eq]
    constructor
    · intro h; exact .inr ⟨hx, h⟩
    · rintro (h | ⟨_, h⟩)
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hx
      · exact h

theorem inertLV_iff (hB : ∀ x ty, s.bound x ty = true ↔ B x ty) {e : Expr} :
    inertLV s e = true ↔ InertL B e := by
  cases e with
  | Evar x ty =>
      simp only [inertLV, hB]
      exact ⟨.var, fun h => by cases h; assumption⟩
  | Eloc b o bf ty =>
      cases bf with
      | Full => simp only [inertLV]; exact ⟨fun _ => .loc, fun _ => trivial⟩
      | Bits => simp only [inertLV]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ => simp only [inertLV]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem inertRV_iff (hB : ∀ x ty, s.bound x ty = true ↔ B x ty) {e : Expr} :
    inertRV s e = true ↔ Inert B e := by
  cases e with
  | Eval => simp only [inertRV]; exact ⟨fun _ => .val, fun _ => trivial⟩
  | Esizeof => simp only [inertRV]; exact ⟨fun _ => .sizeof, fun _ => trivial⟩
  | Ealignof => simp only [inertRV]; exact ⟨fun _ => .alignof, fun _ => trivial⟩
  | Eaddrof l ty =>
      simp only [inertRV, inertLV_iff hB]
      exact ⟨.addrof, fun h => by cases h; assumption⟩
  | Evalof l ty =>
      simp only [inertRV, Bool.and_eq_true, beq_iff_eq, inertLV_iff hB]
      exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => .valof h₁ h₂ h₃,
        fun h => by cases h; exact ⟨⟨by assumption, by assumption⟩, by assumption⟩⟩
  | _ => simp only [inertRV]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem inertK_iff (hB : ∀ x ty, s.bound x ty = true ↔ B x ty) {k : Kind} {e : Expr} :
    inertK s k e = true ↔ InertK B k e := by
  cases k
  · exact inertLV_iff hB
  · exact inertRV_iff hB

theorem countNonInert_eq_zero {ops : List (Kind × Expr)} :
    countNonInert s ops = 0 ↔ ∀ o ∈ ops, inertK s o.1 o.2 = true := by
  simp [countNonInert, List.countP_eq_zero]

/-- The count formulation is equivalent to the pairwise `UnordArgs`, when
`allEF` is the effect-freeness of all operands. -/
theorem unordOK_iff (hB : ∀ x ty, s.bound x ty = true ↔ B x ty) (ops : List (Kind × Expr)) :
    unordOK s ops (ops.all fun o => effectFreeExpr o.2) = true ↔ UnordArgs B ops := by
  have hef : ∀ k e, inertK s k e = true → effectFreeExpr e = true :=
    fun k e h => inertK_effectFree ((inertK_iff hB).1 h)
  suffices H : UnordArgs B ops ↔
      ((∀ o ∈ ops, effectFreeExpr o.2 = true) ∨ countNonInert s ops ≤ 1) by
    rw [H]; simp [unordOK, List.all_eq_true]
  induction ops with
  | nil => simp [UnordArgs]
  | cons o rest ih =>
      obtain ⟨k, e⟩ := o
      have h0 := countNonInert_eq_zero (s := s) (ops := rest)
      simp only [UnordArgs, ih, List.forall_mem_cons]
      by_cases hi : inertK s k e = true
      · have hc : countNonInert s ((k, e) :: rest) = countNonInert s rest := by
          simp [countNonInert, hi]
        have hU : ∀ p : Kind × Expr, Unord2 B k e p.1 p.2 :=
          fun _ => .inr (.inl ((inertK_iff hB).1 hi))
        rw [hc]
        simp only [hU, hef _ _ hi, true_and, implies_true]
      · have hc : countNonInert s ((k, e) :: rest) = countNonInert s rest + 1 := by
          simp [countNonInert, hi]
        rw [hc]
        by_cases he : effectFreeExpr e = true
        · have hU : ∀ p : Kind × Expr, Unord2 B k e p.1 p.2 ↔ effectFreeExpr p.2 = true := by
            intro p
            constructor
            · rintro (⟨_, h⟩ | h | h)
              · exact h
              · exact absurd ((inertK_iff hB).2 h) hi
              · exact hef _ _ ((inertK_iff hB).2 h)
            · exact fun h => .inl ⟨he, h⟩
          simp only [hU, he, true_and]
          constructor
          · rintro ⟨h₁, _⟩
            exact .inl h₁
          · rintro (h | h)
            · exact ⟨h, .inl h⟩
            · have hz : countNonInert s rest = 0 := by omega
              have hall := h0.1 hz
              exact ⟨fun p hp => hef _ _ (hall p hp), .inl fun p hp => hef _ _ (hall p hp)⟩
        · have hU : ∀ p : Kind × Expr, Unord2 B k e p.1 p.2 ↔ inertK s p.1 p.2 = true := by
            intro p
            constructor
            · rintro (⟨h, _⟩ | h | h)
              · exact absurd h he
              · exact absurd ((inertK_iff hB).2 h) hi
              · exact (inertK_iff hB).2 h
            · exact fun h => .inr (.inr ((inertK_iff hB).1 h))
          simp only [hU, he, Bool.false_eq_true, false_and, false_or]
          constructor
          · rintro ⟨h₁, _⟩
            have := h0.2 h₁
            omega
          · intro h
            have hz : countNonInert s rest = 0 := by omega
            have hall := h0.1 hz
            exact ⟨hall, .inl fun p hp => hef _ _ (hall p hp)⟩

theorem unordArgs_pair {k₁ k₂ : Kind} {e₁ e₂ : Expr} :
    UnordArgs B [(k₁, e₁), (k₂, e₂)] ↔ Unord2 B k₁ e₁ k₂ e₂ := by
  simp [UnordArgs]

/-- Two-operand instance of `unordOK_iff`. -/
theorem unord2_iff (hB : ∀ x ty, s.bound x ty = true ↔ B x ty) (k₁ k₂ : Kind) (e₁ e₂ : Expr) :
    unordOK s [(k₁, e₁), (k₂, e₂)] (effectFreeExpr e₁ && effectFreeExpr e₂) = true ↔
      Unord2 B k₁ e₁ k₂ e₂ := by
  rw [← unordArgs_pair, ← unordOK_iff hB]
  simp

private theorem info_snd_aux :
    (∀ e : Expr, (info s e).2 = effectFreeExpr e) ∧
    (∀ es : Exprlist, (infoList s es).2 = effectFreeExprlist es) := by
  have hE : ∀ e : Expr, (info s e).2 = effectFreeExpr e := by
    intro e
    induction e using Expr.rec
      (motive_2 := fun es => (infoList s es).2 = effectFreeExprlist es) <;>
      simp_all [info, infoList, effectFreeExpr, effectFreeExprlist]
  refine ⟨hE, fun es => ?_⟩
  induction es using Exprlist.rec (motive_1 := fun _ => True) with
  | Enil => rfl
  | Econs a as _ ih => simp [infoList, effectFreeExprlist, hE a, ih]
  | _ => trivial

/-- The second component of `info` is `effectFreeExpr`. -/
theorem info_snd (e : Expr) : (info s e).2 = effectFreeExpr e := info_snd_aux.1 e

theorem infoList_snd (es : Exprlist) : (infoList s es).2 = effectFreeExprlist es :=
  info_snd_aux.2 es

theorem all_rvOperands (es : Exprlist) :
    ((rvOperands es).all fun o => effectFreeExpr o.2) = effectFreeExprlist es := by
  induction es using Exprlist.rec (motive_1 := fun _ => True) with
  | Enil => rfl
  | Econs a as _ ih =>
      simp only [rvOperands, exprlistToList, List.map_cons, List.all_cons] at ih ⊢
      rw [ih]; rfl
  | _ => trivial

private theorem checkUnord_iff_aux (hB : ∀ x ty, s.bound x ty = true ↔ B x ty) :
    (∀ e : Expr, checkUnordExpr s e = true ↔ NoUnseqR2 B e) ∧
    (∀ es : Exprlist, checkUnordList s es = true ↔ NoUnseqR2List B es) := by
  have hE : ∀ e : Expr, checkUnordExpr s e = true ↔ NoUnseqR2 B e := by
    intro e
    induction e using Expr.rec
      (motive_2 := fun es => checkUnordList s es = true ↔ NoUnseqR2List B es) with
    | Ebinop _ a b _ iha ihb =>
        simp only [checkUnordExpr, info, Bool.and_eq_true, info_snd] at iha ihb ⊢
        rw [unord2_iff hB, iha, ihb, NoUnseqR2, and_assoc]
    | Eassign l r _ ihl ihr =>
        simp only [checkUnordExpr, info, Bool.and_eq_true, info_snd] at ihl ihr ⊢
        rw [unord2_iff hB, ihl, ihr, NoUnseqR2, and_assoc]
    | Eassignop _ l r _ _ ihl ihr =>
        simp only [checkUnordExpr, info, Bool.and_eq_true, info_snd] at ihl ihr ⊢
        rw [unord2_iff hB, ihl, ihr, NoUnseqR2, and_assoc]
    | Epostincr _ l _ ihl =>
        simp only [checkUnordExpr, info, Bool.and_eq_true, info_snd] at ihl ⊢
        rw [ihl, NoUnseqR2]; rfl
    | Ecall f args _ ihf iha =>
        simp only [checkUnordExpr, checkUnordList, info, Bool.and_eq_true, info_snd,
          infoList_snd] at ihf iha ⊢
        have hall : (effectFreeExpr f && effectFreeExprlist args) =
            (((Kind.RV, f) :: rvOperands args).all fun o => effectFreeExpr o.2) := by
          rw [List.all_cons, all_rvOperands]
        rw [hall, unordOK_iff hB, ihf, iha, NoUnseqR2, and_assoc]
    | Ebuiltin _ _ args _ iha =>
        simp only [checkUnordExpr, checkUnordList, info, Bool.and_eq_true,
          infoList_snd] at iha ⊢
        rw [← all_rvOperands, unordOK_iff hB, iha, NoUnseqR2]
    | Enil => simp [checkUnordList, infoList, NoUnseqR2List]
    | Econs a as iha ihas =>
        simp only [checkUnordExpr, checkUnordList, infoList, Bool.and_eq_true] at iha ihas ⊢
        rw [iha, ihas, NoUnseqR2List]
    | _ => simp_all [checkUnordExpr, info, NoUnseqR2, and_assoc]
  refine ⟨hE, fun es => ?_⟩
  induction es using Exprlist.rec (motive_1 := fun _ => True) with
  | Enil => simp [checkUnordList, infoList, NoUnseqR2List]
  | Econs a as _ ih =>
      simp only [checkUnordList, infoList, Bool.and_eq_true] at ih ⊢
      rw [show (info s a).1 = checkUnordExpr s a from rfl, hE a, ih, NoUnseqR2List]
  | _ => trivial

/-- The checker decides `NoUnseqR2 B` for any binding predicate decided by
`Scope.bound`. -/
theorem checkUnordExpr_iff (hB : ∀ x ty, s.bound x ty = true ↔ B x ty) {e : Expr} :
    checkUnordExpr s e = true ↔ NoUnseqR2 B e :=
  (checkUnord_iff_aux hB).1 e

theorem checkUnordList_iff (hB : ∀ x ty, s.bound x ty = true ↔ B x ty) {es : Exprlist} :
    checkUnordList s es = true ↔ NoUnseqR2List B es :=
  (checkUnord_iff_aux hB).2 es

theorem checkUnordStmt_iff (hB : ∀ x ty, s.bound x ty = true ↔ B x ty) {st : Statement} :
    checkUnordStmt s st = true ↔ StatementNoUnseqR2 B st := by
  induction st using Statement.rec
    (motive_2 := fun ls => checkUnordLabeled s ls = true ↔ LabeledNoUnseqR2 B ls) with
  | Sreturn r =>
      cases r with
      | none => simp [checkUnordStmt, StatementNoUnseqR2]
      | some r => simp only [checkUnordStmt, StatementNoUnseqR2]; exact checkUnordExpr_iff hB
  | _ => simp_all [checkUnordStmt, checkUnordLabeled, StatementNoUnseqR2, LabeledNoUnseqR2,
      checkUnordExpr_iff hB, and_assoc]

theorem checkUnordLabeled_iff (hB : ∀ x ty, s.bound x ty = true ↔ B x ty)
    {ls : LabeledStatements} :
    checkUnordLabeled s ls = true ↔ LabeledNoUnseqR2 B ls := by
  induction ls using LabeledStatements.rec (motive_1 := fun _ => True) with
  | LSnil => simp [checkUnordLabeled, LabeledNoUnseqR2]
  | LScons _ b ls _ ih =>
      simp only [checkUnordLabeled, LabeledNoUnseqR2, Bool.and_eq_true, ih,
        checkUnordStmt_iff hB]
  | _ => trivial

end Spec

/-- Soundness of the expression check in the static scope of a function. -/
theorem checkUnordExpr_spec {p : CsyntaxProgram} {f : Function} {e : Expr} :
    checkUnordExpr (scopeOf p f) e = true → NoUnseqR2 (BoundS p f) e :=
  (checkUnordExpr_iff fun _ _ => bound_scopeOf_iff).1

theorem checkUnordStmt_spec {p : CsyntaxProgram} {f : Function} {st : Statement} :
    checkUnordStmt (scopeOf p f) st = true → StatementNoUnseqR2 (BoundS p f) st :=
  (checkUnordStmt_iff fun _ _ => bound_scopeOf_iff).1

/-- `checkUnorderedProgram` accepts exactly the programs of
`ProgramNoUnseqR2`. -/
theorem checkUnorderedProgram_iff {p : CsyntaxProgram} :
    checkUnorderedProgram p = [] ↔ ProgramNoUnseqR2 p := by
  simp only [checkUnorderedProgram, List.flatMap_eq_nil_iff]
  constructor
  · intro h id f hmem
    have := h _ hmem
    simp only at this
    split at this
    · exact checkUnordStmt_spec (by assumption)
    · simp at this
  · rintro h ⟨id, gd⟩ hmem
    simp only
    split
    · rename_i f
      exact if_pos ((checkUnordStmt_iff fun _ _ => bound_scopeOf_iff).2 (h id f hmem))
    · rfl

/-- Soundness of the whole-program check. -/
theorem checkUnorderedProgram_spec {p : CsyntaxProgram} :
    checkUnorderedProgram p = [] → ProgramNoUnseqR2 p :=
  checkUnorderedProgram_iff.1

end VerifierWFUnordered
end SafeCompCert
