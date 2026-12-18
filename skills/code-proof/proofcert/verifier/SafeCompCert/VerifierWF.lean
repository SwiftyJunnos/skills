/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.Csyntax
import SafeCompCert.CompositeLayout
import SafeCompCert.WKTCheck
import SafeCompCert.VerifierWFCore
import SafeCompCert.VerifierWFUnordered
import SafeCompCert.InitMemFast

/-!
# Executable well-formedness profile for the safety verifier

This file is deliberately outside `CompCert/`: it is verifier-specific code,
not part of the Lean port of CompCert.

The first version of the verifier accepts a conservative source fragment:

* reduction-only expression forms (`Vundef`/pointer constants, `Eloc`,
  `Eparen`) are not checked here: the first pass `SafeSimplExpr` fails on
  them (`Testing/WfQuality/W2Runtime.lean`), so they never reach the proof;
* no volatile type occurs in a function body (as the type of an expression
  node, a cast, a `sizeof`/`alignof` operand, a builtin argument) or as the
  type of a function parameter; no global variable is volatile; no builtin
  call is a volatile load/store or inline assembly.  Volatile types elsewhere
  (return types, local variables, external declarations, global-variable
  types, composite members) are not consumed by the proof and not checked;
* in every C construct whose evaluation order is unspecified (operands of a
  binary operator, both sides of an assignment or compound assignment, the
  function and arguments of a call, the arguments of a builtin) at most one
  operand has side effects, and every other operand is *inert* (discipline
  R2, `VerifierWFUnordered.checkUnorderedProgram`, specified by
  `UnorderedR2.NoUnseqR2`).  Inert means: a constant, `sizeof`/`alignof`,
  the address `&x` of a variable `x` bound in the static scope (locals shadow
  globals), an rvalue use of such a variable whose type decays (array or
  function), or, at run time only, an already-located `Eloc`.  Inert operands
  never read memory, never fault and never emit events.  Siblings that read
  memory (`a[i] = f()`, `p->x + f()`, `x + f()` with `x` scalar) are rejected;
  admitting them (an "R3" with disjointness/no-alias reasoning) is out of
  scope.  The same check also requires the operand of `l++`/`l--` to be
  effect-free (`WfSpec.postincrOperandsPure_of_noUnseqR2`);
* no global, parameter or local variable is named by the identifier `0`
  (`checkIdentifiers`): the global and local environments ignore the key
  `0`, so a variable named `0` would be unbound at run time;
* the temporary-name supply `firstUnused` is positive (temporaries named `0`
  would be unbound, `PTree` ignores the key `0`).  Freshness with respect to
  the program's identifiers is not a premise of the proof, so it is not
  checked;
* no `continue` or `break` occurs free in the increment statement of a `for`
  loop (Csem has no transition for them there; C source cannot produce them,
  since a C `for` increment is an expression);
* the program has an initial state: the symbol `main` is bound in the global
  environment to a defined function (not a variable, not a mere declaration)
  of type `int (void)` (the type required by the initial state of every
  CompCert C semantics; this is the only site of the `mainType` check, and
  it constrains only the function bound to `main`), and the
  initial memory `Genv.initMem` can be built (it cannot, e.g., when a global
  initializer takes the address of an undefined symbol).  Whole-program
  safety quantifies over initial states, so without this check a program
  with no initial state (a translation unit without `main`, ...) would be
  vacuously safe;
* every composite of the program's composite environment is laid out as the
  CompCert composite builder lays it out (`CompositeLayout.LayoutWf`:
  block-copy alignment in `{1,2,4,8}`, dividing a nonnegative size, and
  equal to `1` for a size-`0` composite — this last condition rejects e.g.
  `struct __attribute__((aligned(8))) E {}`, see `CompositeLayout`).  The
  port's `CProgram` no longer records that `progCompEnv` is built from
  `progTypes`, so this is checked rather than assumed;
* every internal function is well kinded (`WKT.programOk`, see
  `SafeCompCert.WKTCheck`): operands have the l-value / r-value kind and the
  `typeof` required by the `Cstrategy` rules (otherwise the source semantics
  is stuck where the SimplExpr translation runs, e.g. `Sdo (Evar x)`).

Short-circuit operators, conditionals, and comma expressions are explicitly
sequenced by C and may therefore contain effects.
-/

namespace SafeCompCert
namespace VerifierWF

open CompCert

private def issue (code : ErrorCode) (path message : String) : List Diagnostic :=
  [{ code, path, message }]

private def child (path suffix : String) : String := path ++ suffix

/-! ## Volatile types and external operations -/

mutual

def typeContainsVolatile : CType → Bool
  | .Tvoid => false
  | .Tint _ _ a | .Tlong _ a | .Tfloat _ a | .Tstruct _ a | .Tunion _ a =>
      a.attrVolatile
  | .Tpointer t a | .Tarray t _ a => a.attrVolatile || typeContainsVolatile t
  | .Tfunction args res _ => typesContainVolatile args || typeContainsVolatile res

def typesContainVolatile : List CType → Bool
  | [] => false
  | ty :: tys => typeContainsVolatile ty || typesContainVolatile tys

end

def TypeNonvolatile (ty : CType) : Prop := typeContainsVolatile ty = false

private def checkType (path : String) (ty : CType) : List Diagnostic :=
  if typeContainsVolatile ty then
    issue .volatileType path "volatile-qualified types are outside VerifierWF"
  else []

private def checkExternal (path : String) : ExternalFunction → List Diagnostic
  | .EF_inline_asm _ _ _ =>
      issue .inlineAssembly path "inline assembly is outside VerifierWF"
  | .EF_vload _ | .EF_vstore _ =>
      issue .volatileBuiltin path "volatile load/store builtins are outside VerifierWF"
  | _ => []

/-! ## Expression and statement checker -/

mutual

def checkExpr (path : String) : Expr → List Diagnostic
  | .Eval _ ty => checkType (child path ".type") ty
  | .Evar _ ty => checkType (child path ".type") ty
  | .Efield e _ ty => checkExpr (child path ".base") e ++ checkType (child path ".type") ty
  | .Evalof e ty => checkExpr (child path ".lvalue") e ++ checkType (child path ".type") ty
  | .Ederef e ty => checkExpr (child path ".pointer") e ++ checkType (child path ".type") ty
  | .Eaddrof e ty => checkExpr (child path ".lvalue") e ++ checkType (child path ".type") ty
  | .Eunop _ e ty => checkExpr (child path ".arg") e ++ checkType (child path ".type") ty
  | .Ebinop _ e₁ e₂ ty =>
      checkExpr (child path ".left") e₁ ++ checkExpr (child path ".right") e₂ ++
      checkType (child path ".type") ty
  | .Ecast e ty => checkExpr (child path ".arg") e ++ checkType (child path ".type") ty
  | .Eseqand e₁ e₂ ty =>
      checkExpr (child path ".left") e₁ ++ checkExpr (child path ".right") e₂ ++
      checkType (child path ".type") ty
  | .Eseqor e₁ e₂ ty =>
      checkExpr (child path ".left") e₁ ++ checkExpr (child path ".right") e₂ ++
      checkType (child path ".type") ty
  | .Econdition e₁ e₂ e₃ ty =>
      checkExpr (child path ".condition") e₁ ++ checkExpr (child path ".then") e₂ ++
      checkExpr (child path ".else") e₃ ++ checkType (child path ".type") ty
  | .Esizeof ty' ty => checkType (child path ".operand-type") ty' ++ checkType (child path ".type") ty
  | .Ealignof ty' ty => checkType (child path ".operand-type") ty' ++ checkType (child path ".type") ty
  | .Eassign lhs rhs ty =>
      checkExpr (child path ".lhs") lhs ++ checkExpr (child path ".rhs") rhs ++
      checkType (child path ".type") ty
  | .Eassignop _ lhs rhs resultTy ty =>
      checkExpr (child path ".lhs") lhs ++ checkExpr (child path ".rhs") rhs ++
      checkType (child path ".result-type") resultTy ++ checkType (child path ".type") ty
  | .Epostincr _ lhs ty =>
      checkExpr (child path ".lhs") lhs ++ checkType (child path ".type") ty
  | .Ecomma e₁ e₂ ty =>
      checkExpr (child path ".first") e₁ ++ checkExpr (child path ".second") e₂ ++
      checkType (child path ".type") ty
  | .Ecall callee args ty =>
      checkExpr (child path ".callee") callee ++ checkExprlist (child path ".args") args ++
      checkType (child path ".type") ty
  | .Ebuiltin ef tys args ty =>
      checkExternal (child path ".external") ef ++
      tys.flatMap (checkType (child path ".arg-type")) ++
      checkExprlist (child path ".args") args ++
      checkType (child path ".type") ty
  | .Eloc _ _ _ ty => checkType (child path ".type") ty
  | .Eparen e castTy ty =>
      checkExpr (child path ".arg") e ++ checkType (child path ".cast-type") castTy ++
      checkType (child path ".type") ty

def checkExprlist (path : String) : Exprlist → List Diagnostic
  | .Enil => []
  | .Econs e es => checkExpr (child path "[0]") e ++ checkExprlist (child path ".tail") es

end

mutual

def checkStatement (path : String) : Statement → List Diagnostic
  | .Sskip | .Sbreak | .Scontinue | .Sgoto _ => []
  | .Sdo e => checkExpr (child path ".expr") e
  | .Ssequence s₁ s₂ => checkStatement (child path ".first") s₁ ++ checkStatement (child path ".second") s₂
  | .Sifthenelse e s₁ s₂ =>
      checkExpr (child path ".condition") e ++ checkStatement (child path ".then") s₁ ++
      checkStatement (child path ".else") s₂
  | .Swhile e s => checkExpr (child path ".condition") e ++ checkStatement (child path ".body") s
  | .Sdowhile e s => checkExpr (child path ".condition") e ++ checkStatement (child path ".body") s
  | .Sfor init e incr body =>
      checkStatement (child path ".init") init ++ checkExpr (child path ".condition") e ++
      checkStatement (child path ".increment") incr ++ checkStatement (child path ".body") body
  | .Sreturn none => []
  | .Sreturn (some e) => checkExpr (child path ".result") e
  | .Sswitch e cases => checkExpr (child path ".selector") e ++ checkLabeled (child path ".cases") cases
  | .Slabel _ s => checkStatement (child path ".body") s

def checkLabeled (path : String) : LabeledStatements → List Diagnostic
  | .LSnil => []
  | .LScons _ s rest => checkStatement (child path "[0]") s ++ checkLabeled (child path ".tail") rest

end

/-! ## Jumps in `for` increments

Csem continues a `for` loop after its increment only on `Sskip`
(`Kfor4`): a `continue` or a `break` reaching the increment continuation is
stuck, whereas Clight (`Kloop2`) accepts `break` and Cshmgen compiles such a
`continue` to an `exit` that leaves the loop.  C source never produces this
shape (a C increment is an expression), so the profile rejects it.

"Free" is relative to the enclosing constructs that bind the jump: loops bind
both `break` and `continue` of their body, `switch` binds `break` only.  The
initialization of a `for` is executed before the loop, so its jumps are free.
-/

mutual

/-- No `continue` occurs free (unbound by an inner loop). -/
def continueFree : Statement → Bool
  | .Scontinue => false
  | .Swhile _ _ | .Sdowhile _ _ => true
  | .Sfor init _ _ _ => continueFree init
  | .Ssequence s₁ s₂ | .Sifthenelse _ s₁ s₂ => continueFree s₁ && continueFree s₂
  | .Sswitch _ cases => continueFreeLabeled cases
  | .Slabel _ s => continueFree s
  | .Sskip | .Sdo _ | .Sbreak | .Sreturn _ | .Sgoto _ => true

def continueFreeLabeled : LabeledStatements → Bool
  | .LSnil => true
  | .LScons _ s rest => continueFree s && continueFreeLabeled rest

end

mutual

/-- No `break` occurs free (unbound by an inner loop or `switch`). -/
def breakFree : Statement → Bool
  | .Sbreak => false
  | .Swhile _ _ | .Sdowhile _ _ | .Sswitch _ _ => true
  | .Sfor init _ _ _ => breakFree init
  | .Ssequence s₁ s₂ | .Sifthenelse _ s₁ s₂ => breakFree s₁ && breakFree s₂
  | .Slabel _ s => breakFree s
  | .Sskip | .Sdo _ | .Scontinue | .Sreturn _ | .Sgoto _ => true

end

mutual

/-- Every `for` increment (at any depth) is free of `continue` and `break`. -/
def forIncrementsOk : Statement → Bool
  | .Sfor init _ incr body =>
      continueFree incr && breakFree incr &&
        forIncrementsOk init && forIncrementsOk incr && forIncrementsOk body
  | .Swhile _ s | .Sdowhile _ s | .Slabel _ s => forIncrementsOk s
  | .Ssequence s₁ s₂ | .Sifthenelse _ s₁ s₂ => forIncrementsOk s₁ && forIncrementsOk s₂
  | .Sswitch _ cases => forIncrementsOkLabeled cases
  | .Sskip | .Sdo _ | .Sbreak | .Scontinue | .Sreturn _ | .Sgoto _ => true

def forIncrementsOkLabeled : LabeledStatements → Bool
  | .LSnil => true
  | .LScons _ s rest => forIncrementsOk s && forIncrementsOkLabeled rest

end

/-- Logical form of the `for`-increment check on every internal function. -/
def ProgramForIncrementsOk (p : CsyntaxProgram) : Prop :=
  ∀ id f, (id, Globdef.Gfun (CFundef.Internal f)) ∈ p.progDefs →
    forIncrementsOk f.fnBody = true

/-! ## Type of `main` -/

/-- The C type of `main` required by the initial states of the CompCert C
    semantics. -/
def mainType : CType := .Tfunction [] typeInt32s ccDefault

/-- The function bound to `main` in the global environment (the one
    `CompCert.InitialState` looks up with `Genv.findSymbol` and
    `Genv.findFunctPtr`) has type `int (void)`.  Other definitions that
    happen to carry the `main` identifier (shadowed by a later one in
    `Genv.globalenv`) are not constrained.  Stated on
    `Genv.globalenv p.toProgram`, which is `(globalenvC p).genvGenv` by
    definition. -/
def MainTypedSource (p : CsyntaxProgram) : Prop :=
  ∀ b fd, Genv.findSymbol (Genv.globalenv p.toProgram) p.progMain = some b →
    Genv.findFunctPtr (Genv.globalenv p.toProgram) b = some fd →
    typeOfFundef fd = mainType

/-! ## Whole-program checker -/

/-- Parameter types and body of an internal function.  Only the parameter
    types are checked for `volatile` at the declaration level: they are the
    ones the function-entry simulation reads (`bind_parameters`); the
    return type, the local-variable types, the external declarations, the
    types of global variables and the composite definitions are not
    consumed by the proof and are therefore not checked. -/
private def checkFunction (path : String) (f : Function) : List Diagnostic :=
  f.fnParams.flatMap (fun x => checkType (child path ".param.type") x.2) ++
  checkStatement (child path ".body") f.fnBody

private def checkGlobdef (path : String) : Globdef CFundefC CType → List Diagnostic
  | .Gfun (.Internal f) => checkFunction path f
  | .Gfun (.External _ _ _ _) => []
  | .Gvar v =>
      if v.gvarVolatile then
        issue .volatileGlobal path "volatile globals are outside VerifierWF"
      else []

/-! ### Characterisations of the passes built from the private helpers

Used by the faster decision of `Wf` of `VerifierWFFast` (track compile-perf/pilot), which decides
`checkProgram fu p = []` pass by pass with Boolean checks; not used by the checker itself. -/

/-- The external functions that `checkExternal` accepts. -/
def externalAllowed : ExternalFunction → Bool
  | .EF_inline_asm _ _ _ | .EF_vload _ | .EF_vstore _ => false
  | _ => true

theorem checkType_eq_nil_iff (path : String) (ty : CType) :
    checkType path ty = [] ↔ typeContainsVolatile ty = false := by
  unfold checkType issue
  split <;> simp_all

theorem checkExternal_eq_nil_iff (path : String) (ef : ExternalFunction) :
    checkExternal path ef = [] ↔ externalAllowed ef = true := by
  cases ef <;> simp [checkExternal, externalAllowed, issue]

theorem checkGlobdef_eq_nil_iff (path : String) (gd : Globdef CFundefC CType) :
    checkGlobdef path gd = [] ↔
      match gd with
      | .Gfun (.Internal f) =>
          (∀ x ∈ f.fnParams, typeContainsVolatile x.2 = false) ∧
            checkStatement (path ++ ".body") f.fnBody = []
      | .Gfun (.External _ _ _ _) => True
      | .Gvar v => v.gvarVolatile = false := by
  match gd with
  | .Gfun (.Internal f) =>
      simp only [checkGlobdef, checkFunction, child, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
        checkType_eq_nil_iff]
  | .Gfun (.External _ _ _ _) => simp [checkGlobdef]
  | .Gvar v =>
      simp only [checkGlobdef, issue]
      split <;> simp_all

/-! ## Existence of an initial state -/

/-- The data of a CompCert C initial state (`CompCert.InitialState`): the
    initial memory exists, and `main` is bound to a function of type
    `int (void)`.  The checker additionally requires `main` to be defined
    (an internal function), not merely declared.  Stated on
    `Genv.globalenv p.toProgram`, which is `(globalenvC p).genvGenv` by
    definition. -/
def HasInitialStateSource (p : CsyntaxProgram) : Prop :=
  ∃ b f m0, Genv.initMem p.toProgram = some m0 ∧
    Genv.findSymbol (Genv.globalenv p.toProgram) p.progMain = some b ∧
    Genv.findFunctPtr (Genv.globalenv p.toProgram) b = some (.Internal f) ∧
    typeOfFundef (.Internal f) = mainType

/-- Executable check of `HasInitialStateSource`. -/
def checkInitialState (p : CsyntaxProgram) : List Diagnostic :=
  (match Genv.findSymbol (Genv.globalenv p.toProgram) p.progMain with
   | none => issue .noInitialState "main" "no global definition is named by `main`"
   | some b =>
       match Genv.findFunctPtr (Genv.globalenv p.toProgram) b with
       | none => issue .noInitialState "main" "`main` is not a function"
       | some (.External _ _ _ _) =>
           issue .noInitialState "main" "`main` is declared but not defined"
       | some fd@(.Internal _) =>
           if typeOfFundef fd == mainType then []
           else issue .mainType "main" "`main` must have type `int (void)`") ++
  (if InitMemFast.initMemOk p.toProgram then []
   else issue .noInitialState "init"
       "the initial memory cannot be built (e.g. a global initializer takes the address of an undefined symbol, or stores at a misaligned offset)")

theorem hasInitialStateSource_of_check {p : CsyntaxProgram}
    (h : checkInitialState p = []) : HasInitialStateSource p := by
  unfold checkInitialState at h
  rw [List.append_eq_nil_iff] at h
  obtain ⟨h₁, h₂⟩ := h
  cases hm : Genv.initMem p.toProgram with
  | none =>
      have hok : InitMemFast.initMemOk p.toProgram = false := by
        rw [← InitMemFast.initMem_isSome_eq, hm]; rfl
      simp [hok, issue] at h₂
  | some m0 =>
      cases hs : Genv.findSymbol (Genv.globalenv p.toProgram) p.progMain with
      | none => rw [hs] at h₁; simp [issue] at h₁
      | some b =>
          cases hf : Genv.findFunctPtr (Genv.globalenv p.toProgram) b with
          | none => simp [hs, hf, issue] at h₁
          | some fd =>
              cases fd with
              | External _ _ _ _ => simp [hs, hf, issue] at h₁
              | Internal f =>
                  simp only [hs, hf] at h₁
                  split at h₁
                  · rename_i ht
                    exact ⟨b, f, m0, hm, hs, hf, by simpa using ht⟩
                  · simp [issue] at h₁

/-- The single `mainType` site lives in `checkInitialState`: the function it
    finds for `main` is the only one `MainTypedSource` constrains. -/
theorem mainTypedSource_of_hasInitialState {p : CsyntaxProgram}
    (h : HasInitialStateSource p) : MainTypedSource p := by
  obtain ⟨b₀, f, _, _, hs₀, hf₀, ht⟩ := h
  intro b fd hs hf
  rw [hs₀] at hs
  cases hs
  rw [hf₀] at hf
  cases hf
  exact ht

/-- `for`-increment jumps and the existence of an initial state
    (`checkInitialState`, appended last; it is also the single site of the
    type of `main`).  Kept as the first block of `checkProgram` so that the
    older blocks keep their positions. -/
private def checkControl (p : CsyntaxProgram) : List Diagnostic :=
  (p.progDefs.flatMap fun named =>
    match named.2 with
    | .Gfun (.Internal f) =>
        if forIncrementsOk f.fnBody then []
        else issue .jumpInForIncrement "defs.body"
          "a `for` increment contains a free `continue` or `break`"
    | _ => []) ++
  checkInitialState p

/-- Layout of the composite environment (`CompositeLayout.layoutOk`). -/
def checkCompEnv (p : CsyntaxProgram) : List Diagnostic :=
  if CompositeLayout.layoutOk p.progCompEnv then []
  else issue .compositeLayout "compEnv"
    "a composite has a block-copy alignment outside {1,2,4,8}, not dividing its size, or a negative size"

/-- Well-kindedness of every internal function (`WKT.globdefOk`), one
    diagnostic per offending definition.  Kept as the last block of
    `checkProgram`. -/
def checkWellKinded (p : CsyntaxProgram) : List Diagnostic :=
  p.progDefs.flatMap fun named =>
    if WKT.globdefOk named.2 then []
    else issue .illKinded "defs.body"
      s!"function {named.1}: an operand has the wrong l-value/r-value kind or type"

/-! ## Identifier `0`

`Ident` is `Nat` in the port and `PTree` treats the key `0` as absent, so a
global or a local named `0` is never bound at runtime (`Evar 0 ty` is stuck in
Csem).  The R2 discipline treats a statically bound variable as inert; the
profile therefore rejects the identifier `0` as a global name or as the name
of a parameter or local variable of an internal function. -/

/-- Logical form of `checkIdentifiers`. -/
def ProgramIdentsPos (p : CsyntaxProgram) : Prop :=
  (∀ x ∈ p.progDefs.map Prod.fst, x ≠ 0) ∧
  ∀ id f, (id, Globdef.Gfun (CFundef.Internal f)) ∈ p.progDefs →
    ∀ x ∈ (f.fnParams ++ f.fnVars).map Prod.fst, x ≠ 0

/-- Executable check of `ProgramIdentsPos`. -/
def checkIdentifiers (p : CsyntaxProgram) : List Diagnostic :=
  (if p.progDefs.any (fun named => named.1 == 0) then
     issue .zeroIdentifier "defs" "a global definition is named by the identifier 0"
   else []) ++
  p.progDefs.flatMap fun named =>
    match named.2 with
    | .Gfun (.Internal f) =>
        if (f.fnParams ++ f.fnVars).any (fun x => x.1 == 0) then
          issue .zeroIdentifier "defs.locals"
            s!"function {named.1}: a parameter or local variable is named by the identifier 0"
        else []
    | _ => []

theorem programIdentsPos_of_check {p : CsyntaxProgram} (h : checkIdentifiers p = []) :
    ProgramIdentsPos p := by
  unfold checkIdentifiers at h
  rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨h₁, h₂⟩ := h
  constructor
  · intro x hx hz
    subst hz
    obtain ⟨⟨y, gd⟩, hmem, rfl⟩ := List.mem_map.mp hx
    have : p.progDefs.any (fun named => named.1 == 0) = true :=
      List.any_eq_true.mpr ⟨_, hmem, by simp⟩
    rw [if_pos this] at h₁
    simp [issue] at h₁
  · intro id f hmem x hx hz
    subst hz
    have h' := h₂ _ hmem
    simp only at h'
    obtain ⟨⟨y, ty⟩, hy, rfl⟩ := List.mem_map.mp hx
    have : (f.fnParams ++ f.fnVars).any (fun x => x.1 == 0) = true :=
      List.any_eq_true.mpr ⟨_, hy, by simp⟩
    rw [if_pos this] at h'
    simp [issue] at h'

/-! ## Builtin calls

CompCert's front end (`C2C.convertExpr`, with `-interp`, which the exporter
sets) turns every call `printf(args)` of the source into
`Ebuiltin (EF_external "printf" sg) tys args ty`, whatever the identifier
`printf` denotes there: the call does not go through the declaration of
`printf`, and it is the only `EF_external` builtin the front end produces.
`checkBuiltinCalls` rejects

* a builtin call with an argument of struct or union type (the types `tys`
  of its arguments);
* a builtin call to `EF_external "printf"` when the program does not
  declare `printf` as the library function, i.e. when no global definition
  is the external declaration `int printf(const char *, ...)` (CompCert's
  types do not record `const`).  The front end gives each global name one
  definition, so this also excludes an internal definition of `printf`
  (`static int printf(...) {...}`) and an implicit declaration.

**Residual trust in the front end.**  `C2C.convertExpr` (C2C.ml:982) matches
*any* `EVar printf`, a parameter or local variable included, after CompCert's
`Rename` and `Cleanup` passes.  The check relies on these two passes for a
parameter or local named `printf`:

* when the global `printf` survives `Cleanup` (it is used somewhere),
  `Rename` renames the local to `printf__1`, and a call through it stays a
  real indirect call (`Ecall`), not a builtin;
* when the global is unused, `Cleanup` drops it, the local keeps the name
  `printf`, the call through it becomes the builtin, and this check rejects
  the program (no standard declaration is left).

So "a builtin `printf` call denotes the library function" follows from the
one definition per global name *and* from `Rename` renaming locals away
from a surviving global name; neither pass is verified here.

A declaration `static int printf(const char *, ...);` that is never defined
is accepted: the export does not record the storage class (and lists the
name in `prog_public` like an `extern` declaration).  C11 6.9p3 requires a
definition for an identifier with internal linkage that is used, and 7.1.3
reserves the name; natively the call links to the library `printf`. -/

/-- A struct or union type. -/
def isCompositeType : CType → Bool
  | .Tstruct _ _ | .Tunion _ _ => true
  | _ => false

/-- `char *`, the type of the format of `printf`. -/
def printfFormatType : CType := .Tpointer (.Tint .I8 .Signed noattr) noattr

/-- The calling convention of `printf`: one fixed argument. -/
def printfCallConv : CallingConvention := ⟨some 1, false, false⟩

/-- The signature the front end gives the declaration of `printf`. -/
def printfDeclSig : Signature := ⟨[.Xptr], .Xint, printfCallConv⟩

/-- The standard declaration of `printf`, as the front end exports it from
`#include <stdio.h>`: `int printf(const char *, ...)`. -/
def isStdPrintfDecl : Globdef CFundefC CType → Bool
  | .Gfun (.External (.EF_external name sg) targs tres cc) =>
      name == "printf" && sg == printfDeclSig && targs == [printfFormatType] &&
        tres == typeInt32s && cc == printfCallConv
  | _ => false

/-- Some global definition is the standard declaration of `printf`. -/
def printfDeclared (p : CsyntaxProgram) : Bool :=
  p.progDefs.any (fun named => isStdPrintfDecl named.2)

/-- A builtin call to `EF_external "printf"`. -/
def isPrintfBuiltin : Expr → Bool
  | .Ebuiltin (.EF_external name _) _ _ _ => name == "printf"
  | _ => false

/-- A builtin call has no argument of struct or union type. -/
def builtinArgsScalar : Expr → Bool
  | .Ebuiltin _ tys _ _ => !tys.any isCompositeType
  | _ => true

mutual

/-- Every node of the expression satisfies `P`. -/
def exprAll (P : Expr → Bool) (e : Expr) : Bool :=
  P e && match e with
  | .Eval _ _ | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ | .Eloc _ _ _ _ => true
  | .Efield e _ _ | .Evalof e _ | .Ederef e _ | .Eaddrof e _ | .Eunop _ e _
  | .Ecast e _ | .Epostincr _ e _ | .Eparen e _ _ => exprAll P e
  | .Ebinop _ a b _ | .Eseqand a b _ | .Eseqor a b _ | .Eassign a b _
  | .Eassignop _ a b _ _ | .Ecomma a b _ => exprAll P a && exprAll P b
  | .Econdition a b c _ => exprAll P a && exprAll P b && exprAll P c
  | .Ecall f args _ => exprAll P f && exprlistAll P args
  | .Ebuiltin _ _ args _ => exprlistAll P args

/-- Every node of every expression of the list satisfies `P`. -/
def exprlistAll (P : Expr → Bool) : Exprlist → Bool
  | .Enil => true
  | .Econs e es => exprAll P e && exprlistAll P es

end

mutual

/-- Every node of every full expression of the statement satisfies `P`. -/
def stmtAll (P : Expr → Bool) : Statement → Bool
  | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => true
  | .Sdo e | .Sreturn (some e) => exprAll P e
  | .Ssequence s₁ s₂ => stmtAll P s₁ && stmtAll P s₂
  | .Sifthenelse e s₁ s₂ => exprAll P e && stmtAll P s₁ && stmtAll P s₂
  | .Swhile e s | .Sdowhile e s => exprAll P e && stmtAll P s
  | .Sfor init e incr body =>
      stmtAll P init && exprAll P e && stmtAll P incr && stmtAll P body
  | .Sswitch e cases => exprAll P e && labeledAll P cases
  | .Slabel _ s => stmtAll P s

/-- `stmtAll` on the statements of a `switch` body. -/
def labeledAll (P : Expr → Bool) : LabeledStatements → Bool
  | .LSnil => true
  | .LScons _ s rest => stmtAll P s && labeledAll P rest

end

/-- The builtin calls of every internal function: no argument of struct or
union type; no call to `printf` unless it is declared as the library
function. -/
def checkBuiltinCalls (p : CsyntaxProgram) : List Diagnostic :=
  p.progDefs.flatMap fun named =>
    match named.2 with
    | .Gfun (.Internal f) =>
        (if stmtAll builtinArgsScalar f.fnBody then []
         else issue .builtinCompositeArg "defs.body"
           s!"function {named.1}: a call to a compiler built-in function (such as printf) has an argument of struct or union type") ++
        (if printfDeclared p || stmtAll (fun d => !isPrintfBuiltin d) f.fnBody then []
         else issue .printfDeclaration "defs.body"
           s!"function {named.1}: printf is called, but the program does not declare it as `int printf(const char *, ...)`")
    | _ => []

/-- Executable, accumulating checker. An empty result means acceptance.

The last block holds the checks added with the R2 discipline: identifier
positivity (`checkIdentifiers`) and the unordered-operand check
`VerifierWFUnordered.checkUnorderedProgram`, with the builtin-call check
`checkBuiltinCalls` between them.  It is grouped so that the older blocks
keep their positions. -/
def checkProgram (firstUnused : Ident) (p : CsyntaxProgram) : List Diagnostic :=
  checkControl p ++
  (if firstUnused = 0 then
     issue .nonPositiveFirstUnused "firstUnused" "firstUnused must be positive"
   else []) ++
  p.progDefs.flatMap (fun named => checkGlobdef "defs" named.2) ++
  checkCompEnv p ++
  checkWellKinded p ++
  (checkIdentifiers p ++ checkBuiltinCalls p ++ VerifierWFUnordered.checkUnorderedProgram p)

/-- The first pass of `checkProgram` (track compile-perf/pilot: `checkProgram_eq_nil_iff`, used by the
    faster decision of `Wf` of `VerifierWFFast`; not used by `checkProgram`). -/
def checkProgramCtl (firstUnused : Ident) (p : CsyntaxProgram) : List Diagnostic :=
  checkControl p ++
  (if firstUnused = 0 then
     issue .nonPositiveFirstUnused "firstUnused" "firstUnused must be positive"
   else [])

/-- `checkProgram` accepts exactly when each of its passes gives no diagnostic. -/
theorem checkProgram_eq_nil_iff (firstUnused : Ident) (p : CsyntaxProgram) :
    checkProgram firstUnused p = [] ↔
      checkProgramCtl firstUnused p = [] ∧
      (∀ named ∈ p.progDefs, checkGlobdef "defs" named.2 = []) ∧
      checkCompEnv p = [] ∧ checkWellKinded p = [] ∧ checkIdentifiers p = [] ∧
      checkBuiltinCalls p = [] ∧ VerifierWFUnordered.checkUnorderedProgram p = [] := by
  simp only [checkProgram, checkProgramCtl, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
    and_assoc]

/-- Logical interface of the executable profile. Future preservation proofs
    should depend on this predicate, not on the diagnostic representation. -/
def Wf (firstUnused : Ident) (p : CsyntaxProgram) : Prop :=
  checkProgram firstUnused p = []

theorem checkProgram_iff (firstUnused : Ident) (p : CsyntaxProgram) :
    checkProgram firstUnused p = [] ↔ Wf firstUnused p := Iff.rfl

instance (firstUnused : Ident) (p : CsyntaxProgram) : Decidable (Wf firstUnused p) :=
  decidable_of_iff (checkProgram firstUnused p = []) (checkProgram_iff firstUnused p)

theorem Wf.check_eq_nil {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) : checkProgram firstUnused p = [] := h

theorem Wf.firstUnused_ne_zero {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) : firstUnused ≠ 0 := by
  intro hz
  subst firstUnused
  simp [Wf, checkProgram, issue] at h

theorem Wf.firstUnused_pos {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) : 0 < firstUnused :=
  Nat.pos_of_ne_zero h.firstUnused_ne_zero

private theorem checkControl_nil {p : CsyntaxProgram} (h : checkControl p = []) :
    (ProgramForIncrementsOk p ∧ MainTypedSource p) ∧ HasInitialStateSource p := by
  unfold checkControl at h
  rw [List.append_eq_nil_iff] at h
  obtain ⟨h, hinit⟩ := h
  have hinit := hasInitialStateSource_of_check hinit
  refine ⟨⟨?_, mainTypedSource_of_hasInitialState hinit⟩, hinit⟩
  simp only [List.flatMap_eq_nil_iff] at h
  intro id f hmem
  have := h _ hmem
  simp only at this
  split at this
  · assumption
  · simp [issue] at this

theorem Wf.forIncrementsOk {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) : ProgramForIncrementsOk p := by
  simp only [Wf, checkProgram, List.append_eq_nil_iff] at h
  exact (checkControl_nil h.1.1.1.1.1).1.1

theorem Wf.mainTyped {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) : MainTypedSource p := by
  simp only [Wf, checkProgram, List.append_eq_nil_iff] at h
  exact (checkControl_nil h.1.1.1.1.1).1.2

/-- An accepted program has the data of a CompCert C initial state. -/
theorem Wf.hasInitialStateSource {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) : HasInitialStateSource p := by
  simp only [Wf, checkProgram, List.append_eq_nil_iff] at h
  exact (checkControl_nil h.1.1.1.1.1).2

/-- The global definitions of an accepted program pass `checkGlobdef`. -/
private theorem Wf.globdefChecked {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) {id : Ident} {gd : Globdef CFundefC CType}
    (hmem : (id, gd) ∈ p.progDefs) : checkGlobdef "defs" gd = [] := by
  simp only [Wf, checkProgram, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  exact h.1.1.1.2 (id, gd) hmem

/-- The body of every internal function of an accepted program passes
    `checkStatement` (volatile types, forbidden builtins, ...). -/
theorem Wf.bodyChecked {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) {id : Ident} {f : Function}
    (hmem : (id, Globdef.Gfun (CFundef.Internal f)) ∈ p.progDefs) :
    checkStatement ("defs" ++ ".body") f.fnBody = [] := by
  have hc := h.globdefChecked hmem
  simp only [checkGlobdef, checkFunction, child, List.append_eq_nil_iff] at hc
  exact hc.2

/-- The parameter types of every internal function of an accepted program are
    non-volatile. -/
theorem Wf.paramsNonvolatile {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) {id : Ident} {f : Function}
    (hmem : (id, Globdef.Gfun (CFundef.Internal f)) ∈ p.progDefs) :
    ∀ x ∈ f.fnParams, TypeNonvolatile x.2 := by
  have hc := h.globdefChecked hmem
  simp only [checkGlobdef, checkFunction, List.append_eq_nil_iff,
    List.flatMap_eq_nil_iff] at hc
  intro x hx
  have hx' := hc.1 x hx
  unfold checkType at hx'
  unfold TypeNonvolatile
  cases hv : typeContainsVolatile x.2 with
  | false => rfl
  | true => simp [hv, issue] at hx'

/-- No global variable of an accepted program is volatile. -/
theorem Wf.gvarNonvolatile {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) {id : Ident} {v : Globvar CType}
    (hmem : (id, Globdef.Gvar v) ∈ p.progDefs) : v.gvarVolatile = false := by
  have hc := h.globdefChecked hmem
  simp only [checkGlobdef] at hc
  cases hv : v.gvarVolatile with
  | false => rfl
  | true => simp [hv, issue] at hc

/-- The composite environment of an accepted program is laid out correctly. -/
theorem Wf.layoutWf {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) : CompositeLayout.LayoutWf p.progCompEnv := by
  simp only [Wf, checkProgram, List.append_eq_nil_iff] at h
  have hc : checkCompEnv p = [] := h.1.1.2
  rw [← CompositeLayout.layoutOk_iff]
  unfold checkCompEnv at hc
  split at hc
  · assumption
  · simp [issue] at hc

/-- Every internal function of an accepted program is well kinded. -/
theorem Wf.wellKinded {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) : WKT.programOk p = true := by
  simp only [Wf, checkProgram, List.append_eq_nil_iff] at h
  have hw : checkWellKinded p = [] := h.1.2
  simp only [checkWellKinded, List.flatMap_eq_nil_iff] at hw
  simp only [WKT.programOk, List.all_eq_true]
  intro x hx
  have := hw x hx
  split at this
  · assumption
  · simp [issue] at this

/-- No global and no local of an internal function is named by `0`. -/
theorem Wf.identsPos {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) : ProgramIdentsPos p := by
  simp only [Wf, checkProgram, List.append_eq_nil_iff] at h
  exact programIdentsPos_of_check h.2.1.1

/-- Every internal function body satisfies the R2 unordered-operand discipline
(`UnorderedR2.ProgramNoUnseqR2`), w.r.t. its static scope. -/
theorem Wf.noUnseqR2 {firstUnused : Ident} {p : CsyntaxProgram}
    (h : Wf firstUnused p) : UnorderedR2.ProgramNoUnseqR2 p := by
  simp only [Wf, checkProgram, List.append_eq_nil_iff] at h
  exact VerifierWFUnordered.checkUnorderedProgram_spec h.2.2

def validate (firstUnused : Ident) (p : CsyntaxProgram) : Except (List Diagnostic) Unit :=
  match checkProgram firstUnused p with
  | [] => .ok ()
  | errors => .error errors

theorem validate_eq_ok_iff (firstUnused : Ident) (p : CsyntaxProgram) :
    validate firstUnused p = .ok () ↔ Wf firstUnused p := by
  simp only [validate, Wf]
  split <;> simp_all

end VerifierWF
end SafeCompCert

namespace SafeCompCert
namespace UnorderedR2

open CompCert

/-- The checker enforces the R2 property, through `checkUnorderedProgram`
(`VerifierWFUnordered.checkUnorderedProgram_spec`). -/
theorem wf_noUnseqR2 {fu : Ident} {p : CsyntaxProgram} (h : VerifierWF.Wf fu p) :
    ProgramNoUnseqR2 p :=
  h.noUnseqR2

end UnorderedR2
end SafeCompCert
