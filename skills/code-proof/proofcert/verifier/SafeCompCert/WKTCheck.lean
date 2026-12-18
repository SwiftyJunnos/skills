/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import CompCert.Cfrontend.Cstrategy

/-!
# WKT checker: the executable well-kindedness / `typeof` check

The Boolean checker `WKT.exprOk` / `WKT.stmtOk` / `WKT.functionOk` /
`WKT.programOk`, split from `SafeCompCert.WKT` (which keeps the
subject-reduction proofs) so that `VerifierWF.checkProgram` can run it
without an import cycle (`WKT` imports `CsemBreakFree`, which imports
`VerifierWF`).  See `SafeCompCert.WKT` for the specification.
-/

namespace SafeCompCert
namespace WKT

open CompCert

/-! ## The checker -/

/-- `e` has kind `k` (as a Boolean). -/
def hasKind (k : Kind) (e : Expr) : Bool := Cstrategy.ExprKind e == k

mutual

/-- Every operand of every node has the kind the strategy expects, and the
    `typeof` side conditions of the strategy rules hold. -/
def exprOk : Expr → Bool
  | .Eval _ _ | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ | .Eloc _ _ _ _ => true
  | .Efield r _ _ | .Ederef r _ | .Eunop _ r _ | .Ecast r _ | .Eparen r _ _ =>
      hasKind .RV r && exprOk r
  | .Evalof l ty => hasKind .LV l && exprOk l && CType.beq ty l.typeof
  | .Eaddrof l _ => hasKind .LV l && exprOk l
  | .Ebinop _ r1 r2 _ | .Eseqand r1 r2 _ | .Eseqor r1 r2 _ =>
      hasKind .RV r1 && exprOk r1 && hasKind .RV r2 && exprOk r2
  | .Econdition r1 r2 r3 _ =>
      hasKind .RV r1 && exprOk r1 && hasKind .RV r2 && exprOk r2 &&
        hasKind .RV r3 && exprOk r3
  | .Eassign l r ty | .Eassignop _ l r _ ty =>
      hasKind .LV l && exprOk l && hasKind .RV r && exprOk r && CType.beq ty l.typeof
  | .Epostincr _ l ty => hasKind .LV l && exprOk l && CType.beq ty l.typeof
  | .Ecomma r1 r2 ty =>
      hasKind .RV r1 && exprOk r1 && hasKind .RV r2 && exprOk r2 && CType.beq ty r2.typeof
  | .Ecall rf args _ => hasKind .RV rf && exprOk rf && exprlistOk args
  | .Ebuiltin _ _ args _ => exprlistOk args

/-- Every argument is a well-kinded r-value. -/
def exprlistOk : Exprlist → Bool
  | .Enil => true
  | .Econs r rl => hasKind .RV r && exprOk r && exprlistOk rl

end

/-- `e` is a well-kinded expression of kind `k`. -/
def wk (k : Kind) (e : Expr) : Bool := hasKind k e && exprOk e

mutual

/-- Every statement-level expression is a well-kinded r-value. -/
def stmtOk : Statement → Bool
  | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => true
  | .Sdo r | .Sreturn (some r) => wk .RV r
  | .Ssequence s1 s2 => stmtOk s1 && stmtOk s2
  | .Sifthenelse r s1 s2 => wk .RV r && stmtOk s1 && stmtOk s2
  | .Swhile r s | .Sdowhile r s => wk .RV r && stmtOk s
  | .Sfor s1 r s2 s3 => stmtOk s1 && wk .RV r && stmtOk s2 && stmtOk s3
  | .Sswitch r ls => wk .RV r && lsOk ls
  | .Slabel _ s => stmtOk s

def lsOk : LabeledStatements → Bool
  | .LSnil => true
  | .LScons _ s ls => stmtOk s && lsOk ls

end

/-- Per-function check. -/
def functionOk (f : Function) : Bool := stmtOk f.fnBody

def fundefOk : CFundefC → Bool
  | .Internal f => functionOk f
  | .External _ _ _ _ => true

/-- Per-definition check. -/
def globdefOk : Globdef CFundefC CType → Bool
  | .Gfun fd => fundefOk fd
  | .Gvar _ => true

/-- Whole-program check: every internal function body passes `stmtOk`. -/
def programOk (p : CsyntaxProgram) : Bool := p.progDefs.all fun idg => globdefOk idg.2

end WKT
end SafeCompCert
