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

public import Core.Interp
public import C.Lib.Std

/-!
# Running a translated C function on case arguments

The C slice reuses the core interpreter (`Core/`, namespace `Cxx`) unchanged
(`Languages/C/README.md`): `int` is `Val.int .i32`, `_Bool` is `Val.bool`, a
struct is `Val.record tag fields` (fields in declaration order) and a fixed
array `T[n]` is `Val.seq T vs` with exactly `n` elements. This file only
converts the conformance cases' untyped arguments to those values, by the
parameter types the frontend records in the translation (`sigs`, `structs`).
The other integer types are `Val.int k` of their kind on the pinned target
(`signed char` `i8`, `short` `i16`, `long` and `long long` `i64`, the
unsigned forms `u8`..`u64`).
-/

@[expose] public section

namespace C
open Cxx

/-- The C types of the slice. -/
inductive CTy where
  | void
  | int
  /-- An integer type of kind `k` other than `int` (`unsigned`, `long`, ...). -/
  | integer (k : IntKind)
  | bool
  | struct (tag : String)
  | array (t : CTy) (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A case argument: an integer, a Boolean, or a list (a struct's fields in
declaration order, or an array's elements; a shorter array list is padded with
zeros, as a C initializer is). -/
inductive Arg where
  | int (z : Int)
  | bool (b : Bool)
  | list (xs : List Arg)
  deriving Repr, Inhabited

/-- The core type of values of `t`. -/
def CTy.core : CTy → Ty
  | .void => .void
  | .int => .int .i32
  | .integer k => .int k
  | .bool => .bool
  | .struct tag => .record tag
  | .array t _ => .seq t.core

/-- The zero value of `t` (the value of an omitted initializer). `fuel`
bounds the nesting of structs. -/
def zero (structs : List (String × List CTy)) : Nat → CTy → Option Val
  | 0, _ => none
  | _ + 1, .void => none
  | _ + 1, .int => some (.int .i32 0)
  | _ + 1, .integer k => some (.int k 0)
  | _ + 1, .bool => some (.bool false)
  | n + 1, .array t k => do
      let z ← zero structs n t
      pure (.seq t.core (List.replicate k z))
  | n + 1, .struct tag => do
      let fs ← structs.lookup tag
      let vs ← fs.mapM (zero structs n)
      pure (.record tag vs)

/-- The value of argument `a` at type `t`; `none` if it does not fit (an
integer outside its type, a list of the wrong length). -/
def toVal (structs : List (String × List CTy)) : Nat → CTy → Arg → Option Val
  | 0, _, _ => none
  | _ + 1, .int, .int z => if IntKind.i32.inRange z then some (.int .i32 z) else none
  | _ + 1, .integer k, .int z => if k.inRange z then some (.int k z) else none
  | _ + 1, .bool, .bool b => some (.bool b)
  | n + 1, .array t k, .list xs =>
      if xs.length ≤ k then do
        let vs ← xs.mapM (toVal structs n t)
        let z ← zero structs n t
        pure (.seq t.core (vs ++ List.replicate (k - xs.length) z))
      else none
  | n + 1, .struct tag, .list xs => do
      let fs ← structs.lookup tag
      if fs.length = xs.length then
        let vs ← (fs.zip xs).mapM fun (t, x) => toVal structs n t x
        pure (.record tag vs)
      else none
  | _ + 1, _, _ => none

/-- The fuel of the argument conversion (`toVal`, `zero`): converting at a type
of nesting `d` (an `int` or `_Bool` 1, an array or struct one more than its
element or deepest field) needs fuel `d`. The frontend rejects types nested
deeper than `MAX_TYPE_DEPTH` = 64 (`Frontend/c2lhl.py`; `features_test.py`
checks that it is at most this), so an accepted program never runs out of it. -/
def typeFuel : Nat := 100

/-- Run function `f` of the translated program `P` on the case arguments:
the arguments are converted at `f`'s parameter types (`sigs`), then the core
interpreter runs with the library table `lib` (the translation's `lib`: `CLib.lib`, or
`CLib.libF64` for a program that uses `double`) and `fuel`. A malformed case is `stuck`. -/
def runCase (P : Program) (structs : List (String × List CTy))
    (sigs : List (String × List CTy × CTy)) (fuel : Nat) (f : String) (args : List Arg)
    (lib : Lib := CLib.lib) :
    Except Abrupt Val :=
  match sigs.lookup f with
  | none => .error (.stuck s!"no signature for {f}")
  | some (ps, _) =>
      if ps.length != args.length then .error (.stuck s!"arity of {f}")
      else match (ps.zip args).mapM fun (t, a) => toVal structs typeFuel t a with
        | none => .error (.stuck s!"case argument outside the parameter type of {f}")
        | some vs => run P lib fuel (fun _ => 0) f vs

end C
