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
  Surface notation for LHL programs and specifications (untrusted:
  every notation unfolds to `LHL.Core` syntax).

  Close to Leanified's `ExprNotation.lean` and `Lang/Notation.lean`, so
  that migrated programs read the same:

  * reads: `V "x"` (local), `G "g"` (global), `A "a" i` (array);
    numerals, `+ - * / %` and unary `-` on `Expr`;
  * booleans: `==? !=? <? <=? >? >=?`, `&&?`, `||?`, `!?`;
  * bit-vectors: `BV.add 32 e₁ e₂`, `BV.ult 64 e₁ e₂`, …;
  * commands: `"x" ::= e` (local), `G "g" ::= e` (global),
    `"a"⟦i⟧ ::= e` or `A "a" i ::= e` (store), `"x" ::= CALL "p" [e, …]`
    (call with result), `CALL "p" [e, …]`, `RET`, `RETURN e`, `SKIP`,
    `HAVOC "x"`, `HAVOCG "g"`, `ASSERT b`, `ASSUME b`, `IF b c₁ c₂`,
    `WHEN b c`, `WHILE b c`, `c₁ ;; c₂`, `block [c₁, …]`;
  * states: `σ.lv "x"`, `σ.gv "g"`, `σ.arr "a"` (and on `GlobalState`:
    `γ.gv "g"`, `γ.arr "a"`).

  String literals coerce to `Var`, `GVar`, `GAVar` and `PName`; which
  store a name targets is always said by the notation (`V`/`G`/`A`, or
  `G` on the left of `::=`).
-/

import LHL.Core

namespace LHL

instance : Coe String Var := ⟨Var.mk⟩
instance : Coe String GVar := ⟨GVar.mk⟩
instance : Coe String GAVar := ⟨GAVar.mk⟩
instance : Coe String PName := ⟨PName.mk⟩

/-! ## Expressions -/

/-- Local scalar read: `V "i"`. -/
abbrev V (x : Var) : Expr := .lvar x

/-- Global scalar read: `G "n"`. -/
abbrev G (gx : GVar) : Expr := .gvar gx

/-- Array read: `A "a" (V "i")`. -/
abbrev A (ga : GAVar) (i : Expr) : Expr := .aread ga i

instance : OfNat Expr n := ⟨.lit (OfNat.ofNat n)⟩
instance : Neg Expr := ⟨.intUnop .neg⟩
instance : Add Expr := ⟨.intBinop .add⟩
instance : Sub Expr := ⟨.intBinop .sub⟩
instance : Mul Expr := ⟨.intBinop .mul⟩
instance : Div Expr := ⟨.intBinop .div⟩
instance : Mod Expr := ⟨.intBinop .mod⟩

/-! Unfolding the arithmetic notation back to `Expr` constructors, so
    that `simp [evalExpr]` sees them. -/
@[simp] theorem Expr.ofNat_def (n : Nat) :
    (OfNat.ofNat n : Expr) = .lit (OfNat.ofNat n) := rfl
@[simp] theorem Expr.neg_def (a : Expr) : -a = .intUnop .neg a := rfl
@[simp] theorem Expr.add_def (a b : Expr) : a + b = .intBinop .add a b := rfl
@[simp] theorem Expr.sub_def (a b : Expr) : a - b = .intBinop .sub a b := rfl
@[simp] theorem Expr.mul_def (a b : Expr) : a * b = .intBinop .mul a b := rfl
@[simp] theorem Expr.div_def (a b : Expr) : a / b = .intBinop .div a b := rfl
@[simp] theorem Expr.mod_def (a b : Expr) : a % b = .intBinop .mod a b := rfl

namespace BV

abbrev lit (w : Nat) (n : Int) : Expr := .bvLit w n
abbrev cast (w : Nat) (e : Expr) : Expr := .bvCast w e
abbrev scast (w : Nat) (e : Expr) : Expr := .bvSCast w e
abbrev neg (w : Nat) (e : Expr) : Expr := .bvUnop w .neg e
abbrev compl (w : Nat) (e : Expr) : Expr := .bvUnop w .not e
abbrev add (w : Nat) (l r : Expr) : Expr := .bvBinop w .add l r
abbrev sub (w : Nat) (l r : Expr) : Expr := .bvBinop w .sub l r
abbrev mul (w : Nat) (l r : Expr) : Expr := .bvBinop w .mul l r
abbrev udiv (w : Nat) (l r : Expr) : Expr := .bvBinop w .udiv l r
abbrev urem (w : Nat) (l r : Expr) : Expr := .bvBinop w .urem l r
abbrev sdiv (w : Nat) (l r : Expr) : Expr := .bvBinop w .sdiv l r
abbrev srem (w : Nat) (l r : Expr) : Expr := .bvBinop w .srem l r
abbrev band (w : Nat) (l r : Expr) : Expr := .bvBinop w .and l r
abbrev bor (w : Nat) (l r : Expr) : Expr := .bvBinop w .or l r
abbrev xor (w : Nat) (l r : Expr) : Expr := .bvBinop w .xor l r
abbrev shl (w : Nat) (l r : Expr) : Expr := .bvBinop w .shl l r
abbrev lshr (w : Nat) (l r : Expr) : Expr := .bvBinop w .lshr l r
abbrev ashr (w : Nat) (l r : Expr) : Expr := .bvBinop w .ashr l r

abbrev eq (w : Nat) (l r : Expr) : BExpr := .bvCmp w .eq l r
abbrev ne (w : Nat) (l r : Expr) : BExpr := .bvCmp w .ne l r
abbrev ult (w : Nat) (l r : Expr) : BExpr := .bvCmp w .ult l r
abbrev ule (w : Nat) (l r : Expr) : BExpr := .bvCmp w .ule l r
abbrev ugt (w : Nat) (l r : Expr) : BExpr := .bvCmp w .ugt l r
abbrev uge (w : Nat) (l r : Expr) : BExpr := .bvCmp w .uge l r
abbrev slt (w : Nat) (l r : Expr) : BExpr := .bvCmp w .slt l r
abbrev sle (w : Nat) (l r : Expr) : BExpr := .bvCmp w .sle l r
abbrev sgt (w : Nat) (l r : Expr) : BExpr := .bvCmp w .sgt l r
abbrev sge (w : Nat) (l r : Expr) : BExpr := .bvCmp w .sge l r

end BV

/-! ## Boolean expressions -/

abbrev BExpr.eq (l r : Expr) : BExpr := .intCmp .eq l r
abbrev BExpr.ne (l r : Expr) : BExpr := .intCmp .ne l r
abbrev BExpr.lt (l r : Expr) : BExpr := .intCmp .lt l r
abbrev BExpr.le (l r : Expr) : BExpr := .intCmp .le l r
abbrev BExpr.gt (l r : Expr) : BExpr := .intCmp .gt l r
abbrev BExpr.ge (l r : Expr) : BExpr := .intCmp .ge l r

infix:50 " ==? " => BExpr.eq
infix:50 " !=? " => BExpr.ne
infix:50 " <? " => BExpr.lt
infix:50 " <=? " => BExpr.le
infix:50 " >? " => BExpr.gt
infix:50 " >=? " => BExpr.ge
infixl:35 " &&? " => BExpr.and
infixl:30 " ||? " => BExpr.or
prefix:40 "!?" => BExpr.not

/-! ## Commands -/

abbrev SKIP : Cmd := .skip
abbrev HAVOC (x : Var) : Cmd := .havocL x
abbrev HAVOCG (gx : GVar) : Cmd := .havocG gx
abbrev ASSERT (b : BExpr) : Cmd := .assert b
abbrev ASSUME (b : BExpr) : Cmd := .assume b
abbrev IF (b : BExpr) (c₁ c₂ : Cmd) : Cmd := .ite b c₁ c₂
abbrev WHEN (b : BExpr) (c : Cmd) : Cmd := .ite b c .skip
abbrev WHILE (b : BExpr) (c : Cmd) : Cmd := .whileDo b c
abbrev RET : Cmd := .ret
abbrev RETURN (e : Expr) : Cmd := .retv e
abbrev CALL (p : PName) (args : List Expr) : Cmd := .call p args
/-- Leanified's `fail`. -/
abbrev FAIL : Cmd := .assert .ff
/-- Leanified's `stop`. -/
abbrev STOP : Cmd := .assume .ff

infixr:20 " ;; " => Cmd.seq

/-- `x ::= e` assigns a local; `G g ::= e` a global; `A a i ::= e`
    stores into an array; `x ::= CALL p args` calls with a result. -/
syntax:25 term:26 " ::= " term:26 : term

/-- Leanified's store notation: `"a"⟦i⟧ ::= e`. -/
syntax:25 term:max "⟦" term "⟧" " ::= " term:26 : term

macro_rules
  | `($a ⟦$i⟧ ::= $e) => `(Cmd.store $a $i $e)

-- Later `macro_rules` are tried first: the fallback (a local) comes first.
macro_rules
  | `($x ::= $e) => `(Cmd.lassign $x $e)
macro_rules
  | `($x ::= CALL $p $args) => `(Cmd.lcall $x $p $args)
macro_rules
  | `(A $a $i ::= $e) => `(Cmd.store $a $i $e)
macro_rules
  | `(G $g ::= $e) => `(Cmd.gassign $g $e)

/-- A sequence from a list; `block [c]` is `c`, `block []` is `skip`. -/
def block : List Cmd → Cmd
  | [] => .skip
  | [c] => c
  | c :: cs => .seq c (block cs)

/-- A procedure from its parameters, locals and body. -/
abbrev proc (params locals : List Var) (body : Cmd) : Proc :=
  { params, locals, body }

/-! ## States -/

abbrev State.lv (σ : State) (x : Var) : Int := σ.loc x
abbrev State.gv (σ : State) (gx : GVar) : Int := σ.glob.vars gx
abbrev State.arr (σ : State) (ga : GAVar) : List Int := σ.glob.arrs ga
abbrev GlobalState.gv (γ : GlobalState) (gx : GVar) : Int := γ.vars gx
abbrev GlobalState.arr (γ : GlobalState) (ga : GAVar) : List Int := γ.arrs ga

end LHL
