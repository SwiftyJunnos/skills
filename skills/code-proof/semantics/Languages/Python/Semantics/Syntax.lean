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

public import Python.Semantics.Value

/-!
# Syntax of the Python slice

What `py2lhl.py` emits from CPython's own `ast` module. Locals are numbered slots,
resolved by the frontend with Python's scoping rule (a name bound anywhere in a
function body is local to the whole body), so a read of a local before its
assignment is an `UnboundLocalError`, not a global lookup. A call of a
module-level function names its callee; a builtin (`len`, `min`) names its key
in the builtin table. Module-level code other than `def` and a docstring is
rejected, so no module global is ever rebound and the static resolution of
names is the dynamic one.
-/

@[expose] public section

namespace Py

inductive BinOp where
  | add | sub | mul
  deriving Repr, DecidableEq, Inhabited

/-- Comparison operators. A chained comparison (`a < b < c`) is rejected by the
frontend. -/
inductive CmpOp where
  | lt | le | gt | ge | eq | ne | is | isNot
  deriving Repr, DecidableEq, Inhabited

inductive UnOp where
  | neg | pos | not
  deriving Repr, DecidableEq, Inhabited

inductive Expr where
  | const (v : Val)
  | var (x : Nat)
  | bin (op : BinOp) (a b : Expr)
  | un (op : UnOp) (a : Expr)
  | cmp (op : CmpOp) (a b : Expr)
  /-- `a and b`: `a` if it is false, else `b`. -/
  | and (a b : Expr)
  /-- `a or b`: `a` if it is true, else `b`. -/
  | or (a b : Expr)
  /-- `a if c else b`. -/
  | ifExp (c a b : Expr)
  /-- A list display: a new list object. -/
  | mkList (es : List Expr)
  | mkTuple (es : List Expr)
  /-- `e[i]`. -/
  | index (e i : Expr)
  /-- `e[lo:hi]` (no step); an omitted bound is `none`. -/
  | slice (e : Expr) (lo hi : Option Expr)
  /-- A call of a module-level function, positional arguments only. -/
  | call (f : String) (args : List Expr)
  /-- A call of a builtin, by key (`Python.Semantics.Interp.builtin`). -/
  | builtin (f : String) (args : List Expr)
  deriving Repr, Inhabited

/-- Assignment targets: a local, or a tuple or list pattern of targets. -/
inductive Target where
  | var (x : Nat)
  | tuple (ts : List Target)
  deriving Repr, Inhabited

inductive Stmt where
  | pass
  | expr (e : Expr)
  | assign (t : Target) (e : Expr)
  /-- `x += e` on a local. -/
  | augAdd (x : Nat) (e : Expr)
  | block (ss : List Stmt)
  | ite (c : Expr) (t e : Stmt)
  /-- `while c: body` (no `else` clause). -/
  | while (c : Expr) (body : Stmt)
  | brk
  | cont
  | ret (e : Option Expr)
  /-- `raise E(args)` / `raise E` for a builtin exception class `E`. -/
  | raise (cls : String) (args : List Expr)
  deriving Repr, Inhabited

structure Func where
  name : String
  /-- The parameters' slots, in order. -/
  params : List Nat
  body : Stmt
  deriving Repr, Inhabited

structure Program where
  funcs : List Func
  deriving Repr, Inhabited

def Program.lookup (p : Program) (f : String) : Option Func :=
  p.funcs.find? (·.name == f)

end Py
