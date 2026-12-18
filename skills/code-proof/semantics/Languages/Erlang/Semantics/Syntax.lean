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

public import Erlang.Semantics.Value

@[expose] public section

namespace Erlang

inductive Pat where
  | wild
  | var (slot : Nat)
  | lit (v : Val)
  | tuple (ps : List Pat)
  | cons (head tail : Pat)
  | alias (a b : Pat)
  /-- `#{K1 := P1, ...}`: literal keys (integers or atoms), each present, its value
  matching its pattern; other keys are ignored. -/
  | map (keys : List Val) (ps : List Pat)
  deriving Repr, Inhabited

inductive BinOp where
  | add | sub | mul | div | rem | eq | ne | lt | le | gt | ge | append
  | and | or | xor
  | band | bor | bxor | bsl | bsr
  /-- `/`: float division (integer operands are converted to floats first). -/
  | fdiv
  deriving Repr, Inhabited
inductive UnOp where
  | plus | neg | not | bnot
  deriving Repr, Inhabited

mutual
inductive Expr where
  | lit (v : Val)
  | var (slot : Nat)
  | tuple (es : List Expr)
  | cons (head tail : Expr)
  | bin (op : BinOp) (a b : Expr)
  | un (op : UnOp) (a : Expr)
  | andalso (a b : Expr)
  | orelse (a b : Expr)
  | call (key : String) (args : List Expr)
  | bif (key : String) (args : List Expr)
  | match (pat : Pat) (rhs : Expr)
  | case (subject : Expr) (clauses : List Clause)
  | ite (clauses : List Clause)
  | block (body : List Expr)
  /-- `fun Name/Arity` of a local function. -/
  | funref (key : String) (arity : Nat)
  /-- `F(Args)` with `F` an expression (a variable in the slice). -/
  | apply (f : Expr) (args : List Expr)
  /-- `#{K1 => V1, ...}`: associations inserted left to right (later keys win). -/
  | mapNew (keys vals : List Expr)
  /-- `try Body of OfClauses catch CatchClauses end` without `after`. An empty `ofCs`
  is a `try` without `of`. A catch clause has two patterns, `[Class, Reason]`. -/
  | tryOf (body : List Expr) (ofCs : List Clause) (catchCs : List Clause)
  /-- `[Head || Pat <- Gen, F1, ..., Fk]`: one generator, filters that are not guard tests. -/
  | lc (head : Expr) (pat : Pat) (gen : Expr) (filters : List Expr)
  deriving Repr, Inhabited
inductive Clause where
  | mk (patterns : List Pat) (guards : List (List Expr)) (body : List Expr)
  deriving Repr, Inhabited
end

structure Func where
  name : String
  exported : Bool
  clauses : List Clause
  deriving Repr, Inhabited
structure Program where
  funcs : List Func
  /-- The environment's `math:log/1` on binary64 bit patterns (a positive finite argument).
  Its contract is "some finite float": proofs quantify over it; the default `none` makes
  every call stuck (the kernel cannot run libm). -/
  mathLog : Option (Nat → Nat) := none
  deriving Inhabited

def Program.lookup (p : Program) (key : String) : Option Func :=
  p.funcs.find? (·.name == key)

end Erlang
