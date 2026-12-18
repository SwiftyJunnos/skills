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

module

public import Hack.Semantics.Value

/-!
# Syntax of the Hack slice

What `Frontend/hack2lhl.py` emits from the pinned `hh_parse` tree, after the
pinned typechecker (`hh_server --check`) and the frontend's own shape checker
accepted the program. Locals (parameters included) are numbered slots, one per
name: Hack locals are function-scoped. Assignments and increments are
statements only (HHVM rejects them as expressions).
-/

@[expose] public section

namespace Hack

inductive BinOp where
  | add | sub
  | lt | le | gt | ge
  /-- `===` (on `int`/`null` operands, statically) and `==` (on ints). -/
  | eq
  /-- `!==` and `!=`, as for `eq`. -/
  | ne
  deriving Repr, DecidableEq, Inhabited

inductive Expr where
  | const (v : Val)
  | var (x : Nat)
  | bin (op : BinOp) (a b : Expr)
  | neg (a : Expr)
  | not (a : Expr)
  /-- `a && b`, `a || b`: the right operand only when needed. -/
  | and (a b : Expr)
  | or (a b : Expr)
  /-- `c ? a : b`. -/
  | cond (c a b : Expr)
  /-- A call of a function of the program. -/
  | call (f : String) (args : List Expr)
  /-- `vec[e, ...]` and `tuple(e, ...)` (a tuple is a vec at run time). -/
  | vec (es : List Expr)
  /-- `a[i]` on a vec or a tuple. -/
  | index (a i : Expr)
  /-- `C\count(a)`. -/
  | count (a : Expr)
  /-- `Vec\slice(a, off)` (`len = none`) or `Vec\slice(a, off, len)`. -/
  | slice (a off : Expr) (len : Option Expr)
  /-- `Vec\concat(a, ...)`. -/
  | concat (es : List Expr)
  /-- `(int)min(a, b, ...)` on ints (the cast is the identity there). -/
  | min (es : List Expr)
  deriving Repr, Inhabited

inductive Stmt where
  | skip
  /-- `$x = e` (also `$x op= e` as `$x = $x op e`, `$x++` as `$x = $x + 1`). -/
  | assign (x : Nat) (e : Expr)
  /-- `$x[i] = e`: `i`, then `e`, then the bounds check. -/
  | setIndex (x : Nat) (i e : Expr)
  /-- `$x[] = e`. -/
  | append (x : Nat) (e : Expr)
  /-- `list($a, $b) = e`, `none` for an empty position. -/
  | destructure (xs : List (Option Nat)) (e : Expr)
  /-- A call as a statement (its result discarded). -/
  | expr (e : Expr)
  | block (ss : List Stmt)
  | ite (c : Expr) (t e : Stmt)
  /-- `while (c) body` and `for (; c; post) body` (`none`: no condition);
  `continue` runs `post`. -/
  | loop (c : Option Expr) (post : Stmt) (body : Stmt)
  | brk
  | cont
  | ret (e : Option Expr)
  /-- `throw new C(...)` with a literal message or none: its class name. -/
  | throw (cls : String)
  deriving Repr, Inhabited

structure Func where
  name : String
  /-- The parameters' slots and types, in order. -/
  params : List (Nat × Ty)
  /-- The declared result type (`void`: none). -/
  ret : Ty
  body : Stmt
  deriving Repr, Inhabited

structure Program where
  funcs : List Func
  deriving Repr, Inhabited

def Program.lookup (p : Program) (f : String) : Option Func :=
  p.funcs.find? (·.name == f)

end Hack
