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

public import Kotlin.Semantics.Value

/-!
# Syntax of the Kotlin slice

What `Frontend/kt2lhl.py` emits from the resolved K2 FIR tree. As in Kotlin, a
statement is an expression: a block's value is its last expression's (`Unit` when
empty), `if`/`when` is `ite`, loops and assignments are `Unit`, and `return`,
`throw`, `break`, `continue` end abruptly. Every operation is the one FIR resolved
(by callable id, never by name), and every conversion is explicit: `Int` operands
of a `Long` operation are widened by `i2l`, as `Long.plus(Int)` does.

Locals (parameters and local variables) are numbered slots, one per
declaration; Kotlin forbids reading a local before it is definitely assigned, so
the static resolution is the dynamic one.
-/

@[expose] public section

namespace Kotlin

/-- The types of an entry function's parameters (the drivers convert case
arguments by them). -/
inductive Ty where
  | int | long | bool
  /-- `Int?` and `Long?` -/
  | nint | nlong
  /-- `List<Long>`: an argument is a `java.util.ArrayList` (`LKind.std`). -/
  | list
  /-- `Pair<A, B>`: never a case argument (the drivers pass none). -/
  | pair
  deriving Repr, DecidableEq, Inhabited

inductive BinOp where
  /-- `+` and `-` on two `Int`s or two `Long`s. -/
  | add | sub
  /-- `compareTo`-based comparisons on two `Int`s or two `Long`s. -/
  | lt | le | gt | ge
  /-- `==` and `!=` (`equals`): numbers and booleans by value, `null`, lists by
  their elements. -/
  | eq | ne
  deriving Repr, DecidableEq, Inhabited

/-- Read-only methods of a `List<Long>` value (`kotlin.collections`). -/
inductive LMeth where
  /-- `size`, `isEmpty()`, `get(i)` (`xs[i]`), `subList(from, to)` -/
  | size | isEmpty | get | subList
  /-- `toList()` (`_Collections.kt`: a copy, `emptyList()` when empty, a
  `SingletonList` for one element, else an `ArrayList`) -/
  | toList
  /-- `toMutableList()`: a new `java.util.ArrayList` (`ArrayList(this)`). -/
  | toMutableList
  /-- `xs + ys` (`Collection.plus(Iterable)`) and `xs + e` (`Collection.plus(T)`):
  a new `java.util.ArrayList`. -/
  | plus | plusElem
  deriving Repr, DecidableEq, Inhabited

/-- Mutating methods of a `MutableList<Long>` local that no other name can see
(the frontend's ownership rule). -/
inductive MMeth where
  /-- `add(e)`, `addAll(c)` (also `+= e`, `+= c`), `set(i, e)` (also `xs[i] = e`) -/
  | add | addAll | set
  deriving Repr, DecidableEq, Inhabited

inductive Expr where
  | lit (v : Val)
  | var (x : Nat)
  /-- `x = e` on a local `var` (also a local's initialiser). -/
  | assign (x : Nat) (e : Expr)
  /-- `{ e1; ...; en }`: the value of `en`, `Unit` if empty. -/
  | block (es : List Expr)
  /-- `if (c) a else b`, `when { c -> a; else -> b }` -/
  | ite (c a b : Expr)
  | while (c body : Expr)
  | doWhile (body c : Expr)
  | brk
  | cont
  | ret (e : Expr)
  /-- `throw C()` / `throw C("...")` for a `java.lang` exception class `C` (the
  message is not modelled), `require` and `check` failures. -/
  | throw (cls : String)
  | bin (op : BinOp) (a b : Expr)
  /-- `unaryMinus` on an `Int` or `Long`. -/
  | neg (a : Expr)
  | not (a : Expr)
  /-- `a && b`, `a || b` -/
  | and (a b : Expr)
  | or (a b : Expr)
  /-- `Int.toLong()` -/
  | i2l (a : Expr)
  /-- `Long.toInt()`: the low 32 bits. -/
  | l2i (a : Expr)
  /-- `minOf(a, b)`, `maxOf(a, b)` on two `Int`s or two `Long`s. -/
  | min (a b : Expr)
  | max (a b : Expr)
  /-- `a!!`: `NullPointerException` on `null`. -/
  | notNull (a : Expr)
  /-- `a ?: b`: `b` only if `a` is `null`. -/
  | elvis (a b : Expr)
  | lcall (m : LMeth) (recv : Expr) (args : List Expr)
  /-- A new list of class `k` with the given elements: `emptyList()`, `listOf()`,
  `listOf(e)`, `listOf(e1, e2, ...)`, `mutableListOf(...)`, `toMutableList()`. -/
  | mkList (k : LKind) (es : List Expr)
  /-- `x.m(args)` for a mutating method on the `MutableList` local `x`. -/
  | mcall (m : MMeth) (x : Nat) (args : List Expr)
  /-- `Pair(a, b)`, `a to b`; `.first`/`component1()`, `.second`/`component2()` -/
  | pair (a b : Expr)
  | fst (a : Expr)
  | snd (a : Expr)
  /-- A call of a function of the program. -/
  | call (f : String) (args : List Expr)
  deriving Repr, Inhabited

structure Func where
  name : String
  /-- The parameters' slots and types, in order. -/
  params : List (Nat × Ty)
  body : Expr
  deriving Repr, Inhabited

structure Program where
  funcs : List Func
  deriving Repr, Inhabited

def Program.lookup (p : Program) (f : String) : Option Func :=
  p.funcs.find? (·.name == f)

end Kotlin
