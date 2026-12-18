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

public import Core.Value

/-!
# Syntax of the C++ slice

What the frontend emits. Locals are numbered slots, resolved by the frontend, so
shadowing never reaches the semantics. Every implicit conversion is an explicit
`conv`/`toBool` (A1). Overloads, templates and default arguments are resolved by
clang before translation; a call names its callee. Library functions are named
by a string key into the library table (`lib/`), keeping library models out of
the language rules.
-/

@[expose] public section

namespace Cxx

inductive CmpOp where
  | lt | le | gt | ge | eq | ne
  deriving Repr, DecidableEq, Inhabited

inductive Expr where
  | lit (v : Val)
  | var (x : Nat)
  /-- Field `i` of a record (`*r.f()` on an unqualified Thrift field, or `r.f`). -/
  | field (e : Expr) (i : Nat)
  /-- Element `i` of a `seq` (`v[i]`); out of range is undefined. -/
  | index (e : Expr) (i : Expr)
  /-- Integral conversion to kind `k`, from an integer or `bool`. -/
  | conv (k : IntKind) (e : Expr)
  /-- Contextual conversion to `bool` of an integer (`≠ 0`) or a `bool`. -/
  | toBool (e : Expr)
  | neg (e : Expr)
  | bnot (e : Expr)
  | lnot (e : Expr)
  | bin (op : BinOp) (e₁ e₂ : Expr)
  | cmp (op : CmpOp) (e₁ e₂ : Expr)
  /-- `&&` and `||`, short-circuiting. -/
  | land (e₁ e₂ : Expr)
  | lor (e₁ e₂ : Expr)
  | cond (c a b : Expr)
  /-- A record built from its fields in declaration order. -/
  | mkRecord (name : String) (fields : List Expr)
  | mkSeq (t : Ty) (elems : List Expr)
  /-- An engaged optional built from a value (`std::optional<T>(e)`). -/
  | mkOpt (t : Ty) (e : Expr)
  /-- An `optional` Thrift field with the given isset bit and stored value. -/
  | mkField (t : Ty) (set : Bool) (e : Expr)
  | call (f : String) (args : List Expr)
  | lib (f : String) (args : List Expr)
  deriving Repr, Inhabited

inductive Place where
  | var (x : Nat)
  | field (p : Place) (i : Nat)
  | index (p : Place) (i : Expr)
  deriving Repr, Inhabited

inductive Stmt where
  | skip
  /-- Declare and initialise a local. -/
  | decl (x : Nat) (e : Expr)
  /-- Declare a scalar local without an initialiser: its value is
  indeterminate, and reading it before an assignment is undefined
  ([basic.indet]). -/
  | declUninit (x : Nat)
  | assign (p : Place) (e : Expr)
  /-- A library mutator applied to a place (`v.push_back(e)`): the place's
  value is replaced by the library function's result (value semantics, A9). -/
  | mutate (p : Place) (f : String) (args : List Expr)
  | eval (e : Expr)
  | block (ss : List Stmt)
  | ite (c : Expr) (t e : Stmt)
  /-- `for (; c; step) body` and `while (c) body` (`step` is `skip`).
  `continue` in `body` still runs `step`. -/
  | loop (c : Expr) (body : Stmt) (step : Stmt)
  | doWhile (body : Stmt) (c : Expr)
  /-- Range-`for` over a `seq`, `omap` or `uset`/`umap` value taken at loop
  entry. Over an unordered container the order is a nondeterministic
  permutation (A11). Checker C6: the body does not modify the container. -/
  | forEach (x : Nat) (e : Expr) (body : Stmt)
  | brk
  | cont
  | ret (e : Option Expr)
  /-- A check macro `CHECK(c)`: if `c` is false, the program crashes or continues,
  nondeterministically (A13). -/
  | check (c : Expr)
  /-- The end of a non-`void` function other than `main`: reaching it is
  undefined ([stmt.return]). The frontend appends it; `main` instead gets
  `return 0` ([basic.start.main]). -/
  | fallOffEnd
  /-- `try { body } catch (...) { h }`: `h` runs when `body` throws a C++
  exception ([except.handle]); crashes, undefined behaviour and the other abrupt
  ends pass through. -/
  | tryAll (body : Stmt) (h : Stmt)
  /-- `try { body } catch (const std::exception&) { h }`, then `catch (...) { k }`
  if `k` is given: a C++ exception whose type derives from `std::exception`
  (`exnStd`) runs `h` with its type tag in `x` (the handler's variable); any
  other runs `k`, or passes through. An exception from `h` or `k` leaves the
  statement. -/
  | tryStd (x : Nat) (body h : Stmt) (k : Option Stmt)
  /-- `{ body }` with a cleanup (the destructors of its objects): `cleanup`
  runs when `body` ends normally, by `return`, `break` or `continue`, or by a
  C++ exception, and then that end resumes; crashes, undefined behaviour,
  `stuck` and fuel exhaustion pass through without it ([stmt.jump],
  [except.ctor]). An exception from `cleanup` ends the program
  (`std::terminate`: destructors are `noexcept`). -/
  | scope (body : Stmt) (cleanup : Stmt)
  deriving Repr, Inhabited

structure Func where
  name : String
  params : List Nat
  body : Stmt
  deriving Repr, Inhabited

structure Program where
  funcs : List Func
  deriving Repr, Inhabited

def Program.lookup (p : Program) (f : String) : Option Func :=
  p.funcs.find? (·.name == f)

end Cxx
