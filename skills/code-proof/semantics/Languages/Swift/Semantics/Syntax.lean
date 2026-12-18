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

public import Swift.Semantics.Value

/-!
# Syntax of the Swift slice

What `Frontend/swift2lhl.py` emits from the type-checked AST of the pinned
`swiftc` (`-dump-ast -dump-ast-format json`, after a full build). Every
operation is the declaration the type checker resolved (by its USR), every
implicit conversion is explicit (`some` for `inject_into_optional`), and a
compound assignment is spelled out.

Locals (parameters and local constants and variables) are numbered slots, one per
declaration; Swift rejects reading a local before it is initialised, so the
static resolution is the dynamic one.
-/

@[expose] public section

namespace Swift

/-- The types of an entry function's parameters (the drivers convert case
arguments by them); `other` for a type no case argument has. -/
inductive Ty where
  | int | bool | nint | arr | other
  deriving Repr, DecidableEq, Inhabited

inductive BinOp where
  /-- trapping `+ - * / %` on `Int` -/
  | add | sub | mul | div | rem
  /-- wrapping `&+ &- &*` -/
  | wadd | wsub | wmul
  /-- `< <= > >=` on `Int` -/
  | lt | le | gt | ge
  deriving Repr, DecidableEq, Inhabited

inductive Expr where
  | lit (v : Val)
  | var (x : Nat)
  | bin (op : BinOp) (a b : Expr)
  /-- `==` / `!=` (`eq = false`) on two values of one type (`Int`, `Bool`, `Int?`,
  `[Int]`): `Equatable` by value. -/
  | eq (isEq : Bool) (a b : Expr)
  /-- prefix `-` on `Int` (traps on `Int.min`) -/
  | neg (a : Expr)
  | not (a : Expr)
  /-- `a && b`, `a || b` (the right side is an autoclosure: only if needed) -/
  | and (a b : Expr)
  | or (a b : Expr)
  /-- `inject_into_optional` -/
  | some (a : Expr)
  /-- `a!`: traps on `nil` -/
  | force (a : Expr)
  /-- `a ?? b`: `b` only if `a` is `nil` -/
  | coalesce (a b : Expr)
  /-- `c ? a : b` -/
  | cond (c a b : Expr)
  /-- `[e1, ..., en]` -/
  | arr (es : List Expr)
  /-- `(e1, ..., en)` -/
  | tup (es : List Expr)
  /-- `t.i` -/
  | proj (a : Expr) (i : Nat)
  /-- `count`, `isEmpty`, `startIndex`, `endIndex` of an array or slice -/
  | count (a : Expr)
  | isEmpty (a : Expr)
  | startIndex (a : Expr)
  | endIndex (a : Expr)
  /-- `a[i]` on an array or slice -/
  | index (a i : Expr)
  /-- `a[lo..<hi]` on an array or slice: the range traps unless `lo <= hi`, then
  the bounds are checked against the base's indices. -/
  | sub (a lo hi : Expr)
  /-- `Array(a)` of an array or slice -/
  | toArray (a : Expr)
  /-- `a + b` on arrays -/
  | concat (a b : Expr)
  /-- `min(a, b)`, `max(a, b)` on `Int` -/
  | min (a b : Expr)
  | max (a b : Expr)
  /-- a call of a function of the program -/
  | call (f : String) (args : List Expr)
  deriving Repr, Inhabited

/-- One condition of an `if` or `while`: a Boolean, or `let x = e` (optional
binding: true and `x := v` when `e` is `Optional(v)`). -/
inductive Cond where
  | bool (e : Expr)
  | bind (x : Nat) (e : Expr)
  deriving Repr, Inhabited

inductive Stmt where
  | skip
  /-- an expression statement (its value is discarded) -/
  | expr (e : Expr)
  /-- `x = e` on a local (also an initialiser); `_ = e` is `expr e` -/
  | assign (x : Nat) (e : Expr)
  | block (ss : List Stmt)
  /-- `if c1, ..., cn { t } else { e }`: the conditions in order, the first false
  one runs `e` -/
  | ite (cs : List Cond) (t e : Stmt)
  | while (cs : List Cond) (body : Stmt)
  /-- `repeat { body } while c` (`continue` goes to the condition) -/
  | repeatWhile (body : Stmt) (c : Expr)
  /-- `for x in lo..<hi` (`closed`: `lo...hi`): the range traps unless `lo <= hi` -/
  | forRange (x : Nat) (lo hi : Expr) (closed : Bool) (body : Stmt)
  /-- `for x in seq` over an array or slice (a copy: the sequence is a value) -/
  | forEach (x : Nat) (seq : Expr) (body : Stmt)
  | brk
  | cont
  | ret (e : Option Expr)
  /-- a trap: `precondition` failure, `fatalError` -/
  | trap
  /-- `x[i] = e` (`op = none`) or `x[i] op= e` on an array local: `i`, then `e`,
  then the index check (and the operation's own check) -/
  | setIndex (x : Nat) (i e : Expr) (op : Option BinOp)
  /-- `x.append(e)` -/
  | append (x : Nat) (e : Expr)
  /-- `x += e`, `x.append(contentsOf: e)` with `e` an array -/
  | appendAll (x : Nat) (e : Expr)
  deriving Repr, Inhabited

structure Func where
  name : String
  params : List (Nat × Ty)
  body : Stmt
  deriving Repr, Inhabited

structure Program where
  funcs : List Func
  deriving Repr, Inhabited

def Program.lookup (p : Program) (f : String) : Option Func :=
  p.funcs.find? (·.name == f)

end Swift
