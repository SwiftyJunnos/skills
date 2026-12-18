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

public import JavaScript.Semantics.Value

/-!
# Syntax of the JavaScript slice

What `js2lhl.py` emits from Acorn's ESTree. Lexical bindings (parameters, `let`,
`const`) are numbered slots, one per declaration, resolved by the frontend with
JavaScript's block scoping: a name refers to the nearest enclosing block that
declares it anywhere in the block, so a read before the declaration has run is a
read of an uninitialised slot (`ReferenceError`, the temporal dead zone).
Entering a block makes its declarations' slots uninitialised again
(`Stmt.block`). `var`, closures, recursion and module-level code other than
function declarations are rejected by the frontend, so the static resolution is
the dynamic one.
-/

@[expose] public section

namespace Js

inductive BinOp where
  | add | sub | lt | le | gt | ge
  /-- `===` -/
  | seq
  /-- `!==` -/
  | sne
  deriving Repr, DecidableEq, Inhabited

inductive UnOp where
  | neg | not
  deriving Repr, DecidableEq, Inhabited

inductive Expr where
  | const (v : Val)
  | var (x : Nat)
  | bin (op : BinOp) (a b : Expr)
  | un (op : UnOp) (a : Expr)
  /-- `a && b`: `a` if it is falsy, else `b`. -/
  | and (a b : Expr)
  /-- `a || b`: `a` if it is truthy, else `b`. -/
  | or (a b : Expr)
  /-- `c ? a : b` -/
  | cond (c a b : Expr)
  /-- An array literal without holes or spread: a new array. -/
  | mkArr (es : List Expr)
  /-- `e[i]` -/
  | index (e i : Expr)
  /-- `e.length` -/
  | length (e : Expr)
  /-- `e.slice(args)` -/
  | slice (e : Expr) (args : List Expr)
  /-- `e.concat(args)` -/
  | concat (e : Expr) (args : List Expr)
  /-- `e.push(args)`; an argument flagged `true` is a spread `...a`. -/
  | push (e : Expr) (args : List (Bool × Expr))
  /-- `Math.min(args)`, at least one argument, no spread. -/
  | min (args : List Expr)
  /-- A call of a module-level function declaration. -/
  | call (f : String) (args : List Expr)
  deriving Repr, Inhabited

inductive Stmt where
  | skip
  | expr (e : Expr)
  /-- The initialisation of a `let` or `const` binding (`let x;` initialises to
  `undefined`). -/
  | decl (x : Nat) (e : Expr)
  /-- `x = e` on an initialised `let` binding or parameter. -/
  | assign (x : Nat) (e : Expr)
  /-- `const [x, y] = e` (`decl = true`) or `[x, y] = e`: array destructuring
  into plain bindings. -/
  | destr (decl : Bool) (xs : List Nat) (e : Expr)
  /-- A block; `clear` are the slots it declares, uninitialised on entry. -/
  | block (clear : List Nat) (ss : List Stmt)
  | ite (c : Expr) (t e : Stmt)
  /-- `while (c) body`, with `step` run after each iteration (also after
  `continue`): a `for` loop's update; `.skip` for `while`. -/
  | while (c : Expr) (body step : Stmt)
  | brk
  | cont
  | ret (e : Option Expr)
  /-- `throw new C(msg)` for a builtin error class `C` (the message is not
  modelled). -/
  | throw (cls : String)
  deriving Repr, Inhabited

structure Func where
  name : String
  /-- The parameters' slots, in order. -/
  params : List Nat
  /-- The kinds each parameter may hold (one list per parameter), inferred by
  the frontend: every coercion position of the body (operands of `+ - < <= > >=`
  and unary `-`, `Math.min` arguments, index keys, `slice` bounds) is statically
  a Number, or `undefined` for a `slice` bound, given these. Calls between
  translated functions are checked by the frontend; `Js.run` checks a call from
  outside. -/
  sig : List (List Kind)
  body : Stmt
  deriving Repr, Inhabited

structure Program where
  funcs : List Func
  deriving Repr, Inhabited

def Program.lookup (p : Program) (f : String) : Option Func :=
  p.funcs.find? (·.name == f)

end Js
