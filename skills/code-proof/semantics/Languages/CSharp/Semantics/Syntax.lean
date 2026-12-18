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

public import CSharp.Semantics.Value

/-!
# Syntax of the C# slice

What `Frontend/cs2lhl` emits from Roslyn's semantic model (`IOperation` trees
of the pinned compiler). Locals and parameters are numbered slots, one per
symbol (scoping and shadowing are resolved by the compiler). Implicit
conversions are explicit here: the frontend emits one for every
`IConversionOperation` that changes a value (narrowing, unwrapping a nullable),
and nothing for those that do not (`int` to `long`, `T` to `T?`, identity,
target-typed conditionals and tuple literals, whose parts are already
converted).
-/

@[expose] public section

namespace CSharp

inductive BinOp where
  | add | sub | mul
  | lt | le | gt | ge | eq | ne
  deriving Repr, DecidableEq, Inhabited

inductive Expr where
  | const (v : Val)
  | var (x : Nat)
  /-- A predefined operator on `int`/`long` (`w` is the operation's type), or
  `==`/`!=` on `bool`. -/
  | bin (w : Width) (op : BinOp) (a b : Expr)
  /-- The lifted form of a predefined operator on `int?`/`long?` (spec §12.4.8). -/
  | lifted (w : Width) (op : BinOp) (a b : Expr)
  | neg (w : Width) (a : Expr)
  | liftedNeg (w : Width) (a : Expr)
  | not (a : Expr)
  /-- `a && b`, `a || b`: the right operand only when needed. -/
  | and (a b : Expr)
  | or (a b : Expr)
  /-- `c ? a : b`. -/
  | cond (c a b : Expr)
  /-- A numeric or nullable conversion: `unwrap` takes the value of a nullable
  (`InvalidOperationException` when null), `narrow` truncates to 32 bits
  (unchecked `(int)` of a `long`); a null source stays null when not unwrapped. -/
  | conv (unwrap narrow : Bool) (a : Expr)
  /-- `e.HasValue`. -/
  | hasValue (a : Expr)
  /-- `a ?? b`. -/
  | coalesce (a b : Expr)
  /-- A call of a static method of the program's class. -/
  | call (f : String) (args : List Expr)
  /-- `Math.Min(a, b)` (`isMin`) or `Math.Max(a, b)` on `int`s or `long`s. -/
  | minMax (isMin : Bool) (a b : Expr)
  /-- `new List<long>()` or `new List<long> { e, ... }`. -/
  | newList (es : List Expr)
  /-- `l.Count`. -/
  | count (l : Expr)
  /-- `l[i]`. -/
  | index (l i : Expr)
  /-- `l.GetRange(i, n)`: a new list (a copy). -/
  | getRange (l i n : Expr)
  /-- `l.Add(v)` (void). -/
  | add (l v : Expr)
  /-- `l.AddRange(s)` with `s` a `List<long>` (void). -/
  | addRange (l s : Expr)
  /-- `l[i] = v` (as a statement). -/
  | setIndex (l i v : Expr)
  /-- `a == b` (`eq`) or `a != b` on two lists: reference equality. -/
  | refEq (eq : Bool) (a b : Expr)
  /-- A tuple literal `(e, ...)`. -/
  | tuple (es : List Expr)
  /-- `t.ItemK` (or the element's name), `k` from 0. -/
  | field (k : Nat) (t : Expr)
  deriving Repr, Inhabited

inductive Stmt where
  | skip
  /-- `x = e` to a local or parameter (also a declaration with an
  initialiser, `x op= e` as `x = x op e`, `x++` as `x = x + 1`). -/
  | assign (x : Nat) (e : Expr)
  /-- `(x1, ..., xn) = e` with `e` a tuple: `e` first, then the slots left to
  right; `none` is a discard. -/
  | deconstruct (xs : List (Option Nat)) (e : Expr)
  /-- An expression statement (a call, `Add`, `AddRange`, an element store). -/
  | expr (e : Expr)
  | block (ss : List Stmt)
  | ite (c : Expr) (t e : Stmt)
  /-- `while (c) body` and `for (; c; post) body` (`none`: no condition);
  `continue` runs `post`. -/
  | loop (c : Option Expr) (post : Stmt) (body : Stmt)
  /-- `do body while (c);`: `continue` goes to the condition. -/
  | doLoop (body : Stmt) (c : Expr)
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
  body : Stmt
  deriving Repr, Inhabited

structure Program where
  funcs : List Func
  deriving Repr, Inhabited

def Program.lookup (p : Program) (f : String) : Option Func :=
  p.funcs.find? (·.name == f)

end CSharp
