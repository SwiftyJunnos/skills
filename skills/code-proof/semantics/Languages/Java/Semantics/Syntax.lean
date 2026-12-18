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

public import Java.Semantics.Value

/-!
# Syntax of the Java slice

What `java2lhl.py` emits from javac's attributed tree. Every implicit conversion
javac performs (JLS 5: widening `int` to `long`, boxing `long` to `Long`,
unboxing `Long` to `long`, the narrowing of a compound assignment) is an explicit
node here: the frontend inserts it from the attributed types, so the interpreter
never converts implicitly (a `Val` of the wrong kind is `stuck`).

Locals (parameters and local variables) are numbered slots, one per declaration.
Java forbids a local to shadow another local of the same method (JLS 6.4) and
javac checks definite assignment (JLS 16), so a slot is always assigned before it
is read and the static resolution is the dynamic one.
-/

@[expose] public section

namespace Java

/-- The types of the slice: the parameter types of an entry function (the
drivers convert case arguments by them), and the static types of locals. -/
inductive Ty where
  | int | long | bool
  /-- `java.lang.Long` -/
  | boxLong
  /-- `java.util.List<Long>` or `java.util.ArrayList<Long>` -/
  | list
  /-- A record declared in the program. -/
  | record (name : String)
  deriving Repr, DecidableEq, Inhabited

inductive BinOp where
  /-- `+` and `-` on two `int`s or two `long`s (the frontend promotes first). -/
  | add | sub
  /-- Numeric comparisons on two `int`s or two `long`s. -/
  | lt | le | gt | ge
  /-- `==` and `!=` on two numbers of one kind, two booleans, or two references
  (identity; `null` included). -/
  | eq | ne
  deriving Repr, DecidableEq, Inhabited

/-- The list methods of the slice, on a `List<Long>` receiver
(`java.util.ArrayList` or its `SubList`). -/
inductive LMeth where
  | size | get | set | add | addAll | subList | isEmpty
  deriving Repr, DecidableEq, Inhabited

inductive Expr where
  | lit (v : Val)
  | var (x : Nat)
  | bin (op : BinOp) (a b : Expr)
  /-- Unary `-` on an `int` or `long`. -/
  | neg (a : Expr)
  | not (a : Expr)
  /-- `a && b` (conditional and: `b` only if `a` is true) -/
  | and (a b : Expr)
  /-- `a || b` -/
  | or (a b : Expr)
  /-- `c ? a : b` -/
  | cond (c a b : Expr)
  /-- Widening `int` to `long` (JLS 5.1.2). -/
  | i2l (a : Expr)
  /-- Narrowing `long` to `int`: the low 32 bits (JLS 5.1.3). -/
  | l2i (a : Expr)
  /-- Boxing `long` to `Long` (JLS 5.1.7). -/
  | box (a : Expr)
  /-- Unboxing `Long` to `long`: `NullPointerException` on `null` (JLS 5.1.8). -/
  | unbox (a : Expr)
  /-- `Math.min(a, b)`, both `int` or both `long`. -/
  | min (a b : Expr)
  /-- `new ArrayList<>()` (`none`) or `new ArrayList<>(c)` (`some c`). -/
  | newList (c : Option Expr)
  /-- `recv.m(args)` for a list method `m`. -/
  | lcall (m : LMeth) (recv : Expr) (args : List Expr)
  /-- `new R(args)` for a record `R` of the program. -/
  | newRecord (cls : String) (args : List Expr)
  /-- `e.c()`: the accessor of the record component at index `i`. -/
  | field (e : Expr) (i : Nat)
  /-- A call of a static method of the program's class. -/
  | call (f : String) (args : List Expr)
  deriving Repr, Inhabited

inductive Stmt where
  | skip
  | expr (e : Expr)
  /-- `x = e` (also a local variable's initialiser). -/
  | assign (x : Nat) (e : Expr)
  | block (ss : List Stmt)
  | ite (c : Expr) (t e : Stmt)
  /-- `while (c) body`, with `step` run after each iteration (also after
  `continue`): a `for` loop's update; `.skip` for `while`. -/
  | while (c : Expr) (body step : Stmt)
  | brk
  | cont
  | ret (e : Option Expr)
  /-- `throw new C(...)` for an exception class `C` of `java.lang` (the message,
  a string literal, is not modelled). -/
  | throw (cls : String)
  deriving Repr, Inhabited

structure Func where
  name : String
  /-- The parameters' slots and types, in order. -/
  params : List (Nat × Ty)
  body : Stmt
  deriving Repr, Inhabited

structure Program where
  funcs : List Func
  deriving Repr, Inhabited

def Program.lookup (p : Program) (f : String) : Option Func :=
  p.funcs.find? (·.name == f)

end Java
