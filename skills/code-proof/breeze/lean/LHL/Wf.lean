-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

/-
  Well-formedness: the static semantics of LHL (relational).  NOT TRUSTED.

  `Holds`, `ProcHolds` and `BigStep` (`LHL/Core.lean`) do not depend on
  it: the semantics is total on every program.  It catches programs that
  are meaningful but probably not what their author meant (a misspelt
  local reads 0, a missing array has length 0), and the benchmark
  generators reject them.  `LHL/WfCheck.lean` decides it (verified).
-/
import LHL.Core

namespace LHL

/-! ## Well-formedness: the static semantics (relational)

    Every name read or written is in scope (locals in the procedure's
    frame, globals in `ints`, arrays declared), calls match the declared
    arity, array sizes are total expressions over the global scalars,
    and declarations are duplicate-free.  Local and global names cannot
    collide: they have different types. -/

/-- The declared array names. -/
def arrNames (prog : Program) : List GAVar :=
  prog.arrays.map Prod.fst

inductive WfExpr (LV : List Var) (GV : List GVar) (GA : List GAVar) :
    Expr → Prop where
  | lit (n : Int) : WfExpr LV GV GA (.lit n)
  | lvar {x : Var} : x ∈ LV → WfExpr LV GV GA (.lvar x)
  | gvar {gx : GVar} : gx ∈ GV → WfExpr LV GV GA (.gvar gx)
  | aread {ga : GAVar} {idx : Expr} :
      ga ∈ GA → WfExpr LV GV GA idx → WfExpr LV GV GA (.aread ga idx)
  | intBinop {op : IntBinOp} {e₁ e₂ : Expr} :
      WfExpr LV GV GA e₁ → WfExpr LV GV GA e₂ →
      WfExpr LV GV GA (.intBinop op e₁ e₂)
  | intUnop {op : IntUnOp} {e : Expr} :
      WfExpr LV GV GA e → WfExpr LV GV GA (.intUnop op e)
  | bvLit (w : Nat) (n : Int) : WfExpr LV GV GA (.bvLit w n)
  | bvCast {w : Nat} {e : Expr} :
      WfExpr LV GV GA e → WfExpr LV GV GA (.bvCast w e)
  | bvSCast {w : Nat} {e : Expr} :
      WfExpr LV GV GA e → WfExpr LV GV GA (.bvSCast w e)
  | bvUnop {w : Nat} {op : BvUnOp} {e : Expr} :
      WfExpr LV GV GA e → WfExpr LV GV GA (.bvUnop w op e)
  | bvBinop {w : Nat} {op : BvBinOp} {e₁ e₂ : Expr} :
      WfExpr LV GV GA e₁ → WfExpr LV GV GA e₂ →
      WfExpr LV GV GA (.bvBinop w op e₁ e₂)

inductive WfBExpr (LV : List Var) (GV : List GVar) (GA : List GAVar) :
    BExpr → Prop where
  | tt : WfBExpr LV GV GA .tt
  | ff : WfBExpr LV GV GA .ff
  | intCmp {op : IntCmpOp} {e₁ e₂ : Expr} :
      WfExpr LV GV GA e₁ → WfExpr LV GV GA e₂ →
      WfBExpr LV GV GA (.intCmp op e₁ e₂)
  | bvCmp {w : Nat} {op : BvCmpOp} {e₁ e₂ : Expr} :
      WfExpr LV GV GA e₁ → WfExpr LV GV GA e₂ →
      WfBExpr LV GV GA (.bvCmp w op e₁ e₂)
  | not {b : BExpr} : WfBExpr LV GV GA b → WfBExpr LV GV GA (.not b)
  | and {b₁ b₂ : BExpr} :
      WfBExpr LV GV GA b₁ → WfBExpr LV GV GA b₂ →
      WfBExpr LV GV GA (.and b₁ b₂)
  | or {b₁ b₂ : BExpr} :
      WfBExpr LV GV GA b₁ → WfBExpr LV GV GA b₂ →
      WfBExpr LV GV GA (.or b₁ b₂)

/-- The bit-vector operators that cannot fault. -/
def BvBinOp.total : BvBinOp → Bool
  | .udiv | .urem | .sdiv | .srem => false
  | _ => true

/-- Total expressions: evaluation cannot fault.  No local reads and no
    array reads (no constructor for them); integer division and modulo
    only by a nonzero literal; no bit-vector division. -/
inductive TotalExpr : Expr → Prop where
  | lit (n : Int) : TotalExpr (.lit n)
  | gvar (gx : GVar) : TotalExpr (.gvar gx)
  | intBinop_nodiv {op : IntBinOp} {e₁ e₂ : Expr} :
      (op = .add ∨ op = .sub ∨ op = .mul) →
      TotalExpr e₁ → TotalExpr e₂ → TotalExpr (.intBinop op e₁ e₂)
  | intBinop_div {e : Expr} {n : Int} :
      TotalExpr e → n ≠ 0 → TotalExpr (.intBinop .div e (.lit n))
  | intBinop_mod {e : Expr} {n : Int} :
      TotalExpr e → n ≠ 0 → TotalExpr (.intBinop .mod e (.lit n))
  | intUnop {op : IntUnOp} {e : Expr} :
      TotalExpr e → TotalExpr (.intUnop op e)
  | bvLit (w : Nat) (n : Int) : TotalExpr (.bvLit w n)
  | bvCast {w : Nat} {e : Expr} : TotalExpr e → TotalExpr (.bvCast w e)
  | bvSCast {w : Nat} {e : Expr} : TotalExpr e → TotalExpr (.bvSCast w e)
  | bvUnop {w : Nat} {op : BvUnOp} {e : Expr} :
      TotalExpr e → TotalExpr (.bvUnop w op e)
  | bvBinop {w : Nat} {op : BvBinOp} {e₁ e₂ : Expr} :
      op.total = true →
      TotalExpr e₁ → TotalExpr e₂ → TotalExpr (.bvBinop w op e₁ e₂)

inductive WfCmd (prog : Program) (LV : List Var) : Cmd → Prop where
  | skip : WfCmd prog LV .skip
  | lassign {x : Var} {e : Expr} :
      x ∈ LV → WfExpr LV prog.ints (arrNames prog) e →
      WfCmd prog LV (.lassign x e)
  | gassign {gx : GVar} {e : Expr} :
      gx ∈ prog.ints → WfExpr LV prog.ints (arrNames prog) e →
      WfCmd prog LV (.gassign gx e)
  | store {ga : GAVar} {idx val : Expr} :
      ga ∈ arrNames prog →
      WfExpr LV prog.ints (arrNames prog) idx →
      WfExpr LV prog.ints (arrNames prog) val →
      WfCmd prog LV (.store ga idx val)
  | havocL {x : Var} : x ∈ LV → WfCmd prog LV (.havocL x)
  | havocG {gx : GVar} : gx ∈ prog.ints → WfCmd prog LV (.havocG gx)
  | assert {b : BExpr} :
      WfBExpr LV prog.ints (arrNames prog) b → WfCmd prog LV (.assert b)
  | assume {b : BExpr} :
      WfBExpr LV prog.ints (arrNames prog) b → WfCmd prog LV (.assume b)
  | ret : WfCmd prog LV .ret
  | retv {e : Expr} :
      WfExpr LV prog.ints (arrNames prog) e → WfCmd prog LV (.retv e)
  | call {p : PName} {args : List Expr} {proc : Proc} :
      findProc prog.procs p = some proc →
      args.length = proc.params.length →
      (∀ e ∈ args, WfExpr LV prog.ints (arrNames prog) e) →
      WfCmd prog LV (.call p args)
  | lcall {x : Var} {p : PName} {args : List Expr} {proc : Proc} :
      x ∈ LV →
      findProc prog.procs p = some proc →
      args.length = proc.params.length →
      (∀ e ∈ args, WfExpr LV prog.ints (arrNames prog) e) →
      WfCmd prog LV (.lcall x p args)
  | seq {c₁ c₂ : Cmd} :
      WfCmd prog LV c₁ → WfCmd prog LV c₂ → WfCmd prog LV (.seq c₁ c₂)
  | ite {b : BExpr} {c₁ c₂ : Cmd} :
      WfBExpr LV prog.ints (arrNames prog) b →
      WfCmd prog LV c₁ → WfCmd prog LV c₂ → WfCmd prog LV (.ite b c₁ c₂)
  | whileDo {b : BExpr} {c : Cmd} :
      WfBExpr LV prog.ints (arrNames prog) b →
      WfCmd prog LV c → WfCmd prog LV (.whileDo b c)

/-- A procedure is well-formed when its parameters and locals are
    pairwise distinct and its body is in their scope. -/
def WfProc (prog : Program) (proc : Proc) : Prop :=
  (proc.params ++ proc.locals).Nodup ∧
  WfCmd prog (proc.params ++ proc.locals) proc.body

/-- A program is well-formed when global scalar, array and procedure
    names are each duplicate-free, every array size is a total
    expression over the global scalars, every procedure is well-formed,
    and `main` exists and takes no argument.  (Duplicates would still
    resolve first-declaration-wins; they are forbidden so that a program
    says what it means.) -/
structure WfProgram (prog : Program) : Prop where
  ints_nodup : prog.ints.Nodup
  arrays_nodup : (arrNames prog).Nodup
  procs_nodup : (prog.procs.map Prod.fst).Nodup
  sizes : ∀ ga e, (ga, e) ∈ prog.arrays →
    WfExpr [] prog.ints [] e ∧ TotalExpr e
  procs : ∀ p proc, (p, proc) ∈ prog.procs → WfProc prog proc
  main : ∃ proc, findProc prog.procs prog.main = some proc ∧
    proc.params = []

end LHL
