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
public import Cpp.Lib.Std

/-!
# Running a translated C++20 function on case arguments

The Cpp slice reuses the core interpreter (`Core/`, namespace `Cxx`) unchanged
(`Languages/Cpp/README.md`): integer types are `Val.int k`, `bool` is
`Val.bool`, an aggregate struct is `Val.record tag fields` (fields in
declaration order), and a fixed array `T[n]` is `Val.seq T vs` with exactly
`n` elements. This file converts the conformance cases' untyped arguments to
those values by the parameter types the frontend records in the translation
(`sigs`, `structs`).
-/

@[expose] public section

namespace Cpp
open Cxx

/-- The C++20 types of the slice. -/
inductive CppTy where
  | void
  | int (k : IntKind)
  | bool
  | struct (tag : String)
  | array (t : CppTy) (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A case argument: an integer, a Boolean, or a list (a struct's fields in
declaration order, or an array's elements; a shorter array list is padded with
zeros, as a C++ aggregate initializer is). -/
inductive Arg where
  | int (z : Int)
  | bool (b : Bool)
  | list (xs : List Arg)
  deriving Repr, Inhabited

/-- The core type of values of `t`. -/
def CppTy.core : CppTy → Ty
  | .void => .void
  | .int k => .int k
  | .bool => .bool
  | .struct tag => .record tag
  | .array t _ => .seq t.core

/-- The zero value of `t` (the value of an omitted aggregate initializer).
`fuel` bounds the nesting of structs. -/
def zero (structs : List (String × List CppTy)) : Nat → CppTy → Option Val
  | 0, _ => none
  | _ + 1, .void => none
  | _ + 1, .int k => some (.int k 0)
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
def toVal (structs : List (String × List CppTy)) : Nat → CppTy → Arg → Option Val
  | 0, _, _ => none
  | _ + 1, .int k, .int z => if k.inRange z then some (.int k z) else none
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
of nesting `d` needs fuel `d`. The frontend rejects types nested deeper than
`MAX_TYPE_DEPTH` = 64 (`Frontend/cpp2lhl.py`; `features_test.py` checks that
it is at most this), so an accepted program never runs out of it. -/
def typeFuel : Nat := 100

/-- Run function `f` of the translated program `P` on the case arguments:
the arguments are converted at `f`'s parameter types (`sigs`), then the core
interpreter runs with the Cpp library and `fuel`. A malformed case is `stuck`. -/
def runCase (P : Program) (structs : List (String × List CppTy))
    (sigs : List (String × List CppTy × CppTy)) (fuel : Nat) (f : String) (args : List Arg) :
    Except Abrupt Val :=
  match sigs.lookup f with
  | none => .error (.stuck s!"no signature for {f}")
  | some (ps, _) =>
      if ps.length != args.length then .error (.stuck s!"arity of {f}")
      else match (ps.zip args).mapM fun (t, a) => toVal structs typeFuel t a with
        | none => .error (.stuck s!"case argument outside the parameter type of {f}")
        | some vs => run P CppLib.lib fuel (fun _ => 0) f vs

end Cpp
