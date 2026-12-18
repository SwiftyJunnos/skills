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

public import Go.Semantics.Value

/-!
# Syntax of the Go slice

What `Frontend/gotolhl` emits from `go/ast` and `go/types`. Locals are numbered
slots, one per `types.Var` object (Go's block scoping and shadowing are resolved
by the type checker, so one slot is one variable). Every declaration is
translated to an assignment of its initial value (a zero value when it has
none): Go has no uninitialised reads. Constant expressions arrive folded
(`types.TypeAndValue.Value`, exact arbitrary-precision arithmetic as the
compiler's), so `const` declarations leave no trace.
-/

@[expose] public section

namespace Go

inductive BinOp where
  | add | sub | mul
  | lt | le | gt | ge | eq | ne
  deriving Repr, DecidableEq, Inhabited

inductive UnOp where
  | neg | not
  deriving Repr, DecidableEq, Inhabited

inductive Expr where
  | const (v : Val)
  | var (x : Nat)
  | bin (op : BinOp) (a b : Expr)
  | un (op : UnOp) (a : Expr)
  /-- `a && b`: `b` only if `a` is true. -/
  | and (a b : Expr)
  /-- `a || b`: `b` only if `a` is false. -/
  | or (a b : Expr)
  /-- A call of a single-result top-level function, in an expression. -/
  | call (f : String) (args : List Expr)
  /-- `min(e, ...)` on `int` operands. -/
  | min (es : List Expr)
  /-- `len(s)` of a `[]int`. -/
  | len (s : Expr)
  /-- `[]int{e, ...}`: a new backing array, capacity = length. -/
  | mkSlice (es : List Expr)
  /-- `s[i]`. -/
  | index (s i : Expr)
  /-- `s[lo:hi]` (two-index form); an omitted bound is `none` (`0`, `len(s)`). -/
  | slice (s : Expr) (lo hi : Option Expr)
  /-- `append(s, e, ...)`. -/
  | append (s : Expr) (es : List Expr)
  /-- `append(s, t...)`. -/
  | appendSpread (s t : Expr)
  deriving Repr, Inhabited

inductive Stmt where
  | skip
  /-- `x1, ..., xn = e1, ..., en` (also `:=`, `var`): every right-hand side is
  evaluated first, then the slots are assigned left to right (Go spec,
  "Assignment statements"). `none` is the blank identifier `_`. -/
  | assign (xs : List (Option Nat)) (es : List Expr)
  /-- `x1, ..., xn = f(args)` for a function with `n` results. -/
  | assignCall (xs : List (Option Nat)) (f : String) (args : List Expr)
  /-- A call statement; its results are discarded. -/
  | callStmt (f : String) (args : List Expr)
  | block (ss : List Stmt)
  | ite (c : Expr) (t e : Stmt)
  /-- `for cond { body }` with its post statement (`for init; cond; post`, the
  init statement emitted before it); `none` is a missing condition (`true`).
  `continue` runs `post`. -/
  | loop (c : Option Expr) (post : Stmt) (body : Stmt)
  | brk
  | cont
  /-- `return e1, ..., en` (a bare return of named results lists their slots). -/
  | ret (es : List Expr)
  /-- `panic(c)` with a constant `c` (its value is not part of the outcome). -/
  | panic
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

end Go
