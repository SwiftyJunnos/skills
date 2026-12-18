/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.Csyntax

/-!
# Core vocabulary of the verifier's well-formedness profile

Definitions shared by the executable checker `SafeCompCert.VerifierWF` and by
the R2 unordered-operand discipline (`SafeCompCert.UnorderedR2`,
`SafeCompCert.VerifierWFUnordered`), which `VerifierWF.checkProgram` runs:

* the diagnostic vocabulary (`ErrorCode`, `Diagnostic`);
* syntactic effect-freedom (`effectFreeExpr`, `EffectFree`);
* `InertDebt.decays`: the access modes whose r-value use yields the address
  itself (no load).  It lives here, in the `InertDebt` namespace of its
  semantic users, so that the R2 checker can be part of `checkProgram`.
-/

namespace SafeCompCert
namespace VerifierWF

open CompCert

/-- Stable categories intended for diagnostics and regression tests. -/
inductive ErrorCode where
  | nonPositiveFirstUnused
  | volatileType
  | volatileGlobal
  | volatileBuiltin
  | inlineAssembly
  | unorderedEffect
  | jumpInForIncrement
  | mainType
  | compositeLayout
  | illKinded
  | noInitialState
  | zeroIdentifier
  | builtinCompositeArg
  | printfDeclaration
  deriving Repr, DecidableEq, BEq

/-- A checker error. `path` identifies a source-AST position, independently of
    pretty-printing or source locations (which Csyntax does not carry). -/
structure Diagnostic where
  code : ErrorCode
  path : String
  message : String
  deriving Repr, DecidableEq, BEq

/-! ## Effects -/

mutual

/-- Syntactic absence of effects. Memory reads are pure here; volatile reads
    are rejected independently by `checkExpr`. -/
def effectFreeExpr : Expr → Bool
  | .Eval _ _ | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ | .Eloc _ _ _ _ => true
  | .Efield e _ _ | .Evalof e _ | .Ederef e _ | .Eaddrof e _
  | .Eunop _ e _ | .Ecast e _ | .Eparen e _ _ => effectFreeExpr e
  | .Ebinop _ e₁ e₂ _ | .Eseqand e₁ e₂ _ | .Eseqor e₁ e₂ _
  | .Ecomma e₁ e₂ _ => effectFreeExpr e₁ && effectFreeExpr e₂
  | .Econdition e₁ e₂ e₃ _ =>
      effectFreeExpr e₁ && effectFreeExpr e₂ && effectFreeExpr e₃
  | .Eassign _ _ _ | .Eassignop _ _ _ _ _ | .Epostincr _ _ _
  | .Ecall _ _ _ | .Ebuiltin _ _ _ _ => false

def effectFreeExprlist : Exprlist → Bool
  | .Enil => true
  | .Econs e es => effectFreeExpr e && effectFreeExprlist es

end

def EffectFree (e : Expr) : Prop := effectFreeExpr e = true
def EffectFreeList (es : Exprlist) : Prop := effectFreeExprlist es = true

theorem effectFreeExpr_iff (e : Expr) : effectFreeExpr e = true ↔ EffectFree e := Iff.rfl
theorem effectFreeExprlist_iff (es : Exprlist) :
    effectFreeExprlist es = true ↔ EffectFreeList es := Iff.rfl

end VerifierWF

namespace InertDebt

open CompCert

/-- Access modes whose rvalue use yields the address itself (no load). -/
def decays (ty : CType) : Bool :=
  match accessMode ty with
  | .By_reference | .By_copy => true
  | _ => false

end InertDebt
end SafeCompCert
