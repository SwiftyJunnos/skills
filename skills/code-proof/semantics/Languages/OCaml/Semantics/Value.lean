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

@[expose] public section

namespace OCaml

/-- OCaml 5.5.1 amd64: a signed 63-bit tagged integer. -/
def wrap (z : Int) : Int := Int.bmod z (2 ^ 63)
def intMin : Int := -(2 ^ 62)
def intMax : Int := 2 ^ 62 - 1
/-- Two's complement bits of a 63-bit int, as a natural number below 2^63. -/
def toU (z : Int) : Nat := (z % 2 ^ 63).toNat
/-- A natural number below 2^63 read back as a signed 63-bit int. -/
def ofU (u : Nat) : Int := wrap u

/-- Intconv slice: `z` wrapped into the signed `n`-bit range (`Int32.of_int`, `Int64.to_int`, ...:
the low `n` bits read as two's complement). `wrap = wrapN 63`. -/
def wrapN (n : Nat) (z : Int) : Int := Int.bmod z (2 ^ n)
/-- Intconv slice: the `n`-bit two's complement bits of `z`, as a natural number below 2^n. -/
def toUN (n : Nat) (z : Int) : Nat := (z % 2 ^ n).toNat

inductive Val where
  | int (z : Int)
  | bool (b : Bool)
  | unit
  | list (vs : List Val)
  | none
  | some (v : Val)
  | tuple (vs : List Val)
  /-- Only literal exception messages, never general string expressions. -/
  | message (s : String)
  /-- A top-level function used as a value: no captured environment, no partial
  application (the frontend admits a function value only at its full arity). -/
  | fn (name : String)
  /-- A closure (extended slice): the function `name` with captured values. A call with
  arguments `vs` calls `name` with `pre ++ vs ++ post`. A capturing lambda or local
  function is lifted to a top-level function taking its captured variables first
  (`pre`, `post = []`); a partial application `f a ~l:b` (one contiguous block of
  parameters omitted) captures the given arguments on each side of the block. OCaml
  variables are immutable, so capturing a value is capturing the variable. -/
  | closure (name : String) (pre post : List Val)
  /-- A constant constructor of a variant type whose constructors are all constant
  (an enum such as `Month.t`); the type is fixed by OCaml's typing. -/
  | ctor (name : String)
  /-- A read-only array (a literal `[| ... |]`, possibly viewed as an `iarray`). No
  operation writes it; reads are bounds-checked. -/
  | arr (vs : List Val)
  /-- A computed string (sprintf, string_of_int) whose contents the slice never
  inspects: it may only be passed on and dropped by an hidden printf raise. -/
  | hidden
  /-- A heap location (heap slice, `--heap`): a mutable record or a `ref`, allocated as a
  block of fields in the run's heap (`State.heap`, index = location). Physical equality
  (`==`) compares locations. -/
  | loc (l : Nat)
  /-- An exception as a value (heap slice): bound by a handler or an exception case
  `exception e -> ...` and re-raised by `raise e`. -/
  | exn (name : String) (args : List Val)
  /-- A string (strings slice, `--strings`): its bytes, each in [0, 256). OCaml strings are
  immutable byte sequences; a `char` is the immediate `.int c` with `c` in [0, 256). -/
  | str (bs : List Nat)
  /-- A byte of a `Bytes.create` buffer not written yet (strings slice): its contents are
  unspecified, so reading it, or converting a buffer holding it, is a stuck run. -/
  | uninit
  /-- A byte of a buffer that `Bytes.unsafe_to_string` turned into a string (strings slice):
  the buffer may no longer be read or written (Base's `~no_mutation_while_string_reachable`
  contract), so any later access is a stuck run. -/
  | frozen
  deriving Repr, Inhabited

mutual
def Val.beq : Val → Val → Bool
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .unit, .unit | .none, .none => true
  | .some a, .some b => Val.beq a b
  | .list a, .list b | .tuple a, .tuple b => valsEq a b
  | .message a, .message b => a == b
  | .ctor a, .ctor b => a == b
  | .arr a, .arr b => valsEq a b
  | .str a, .str b => a == b
  | _, _ => false
def valsEq : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => Val.beq a b && valsEq as bs
  | _, _ => false
end
instance : BEq Val := ⟨Val.beq⟩

inductive Ty where
  | int | bool | unit | list | option
  | tuple (ts : List Ty)
  /-- A function type (the value is `.fn`). -/
  | fn
  /-- A type variable: any value (OCaml's typing fixes it at each use). -/
  | any
  /-- A variant type of constant constructors only, listed in declaration order. -/
  | enum (ctors : List String)
  /-- `int array` or `int iarray` (read-only in the slice). -/
  | intArray
  /-- `string`: a literal message or an hidden computed string. -/
  | str
  /-- `t option` for a slice type `t` other than int (an optional argument's value). -/
  | opt (t : Ty)
  /-- `char` (strings slice): an `.int` in [0, 256). -/
  | char
  /-- `int32`, `int64`, `nativeint` (intconv slice, `--intconv`): boxed integers, each an
  `.int z` in its two's complement range (32, 64 and, on the pinned amd64, 64 bits). OCaml's
  typing keeps them apart from `int`, so they share the `.int` value. -/
  | int32 | int64 | nativeint
  /-- string in library mode (`--lib`), as a pass-through value only: printable ASCII
  literals (`.message`) and parameters passed on; no string operation is in that slice
  (the extended slice's strings are `str`). -/
  | string
  deriving Repr, Inhabited

mutual
def Ty.admits : Ty → Val → Bool
  | .int, .int z => decide (intMin ≤ z ∧ z ≤ intMax)
  | .bool, .bool _ | .unit, .unit => true
  | .list, .list vs => vs.all (fun v => match v with | .int z => decide (intMin ≤ z ∧ z ≤ intMax) | _ => false)
  | .option, .none => true
  | .option, .some (.int z) => decide (intMin ≤ z ∧ z ≤ intMax)
  | .tuple ts, .tuple vs => admitsList ts vs
  | .fn, .fn _ => true
  | .fn, .closure _ _ _ => true
  | .any, _ => true
  | .enum cs, .ctor c => cs.contains c
  | .str, .message _ | .str, .hidden => true
  | .str, .str bs => bs.all (· < 256)
  | .char, .int z => decide (0 ≤ z ∧ z < 256)
  | .int32, .int z => decide (-(2 ^ 31) ≤ z ∧ z < 2 ^ 31)
  | .int64, .int z => decide (-(2 ^ 63) ≤ z ∧ z < 2 ^ 63)
  | .nativeint, .int z => decide (-(2 ^ 63) ≤ z ∧ z < 2 ^ 63)
  | .opt _, .none => true
  | .opt t, .some v => t.admits v
  | .intArray, .arr vs => vs.all (fun v => match v with | .int z => decide (intMin ≤ z ∧ z ≤ intMax) | _ => false)
  | .string, .message _ => true
  | _, _ => false
def admitsList : List Ty → List Val → Bool
  | [], [] => true
  | t :: ts, v :: vs => t.admits v && admitsList ts vs
  | _, _ => false
end
end OCaml
