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

/-!
# Values of the Python slice

CPython 3.12 (`Languages/Python/oracle.toml`). The slice has the immutable values
`None`, `bool`, `int` (unbounded, `Int`), `str` and `tuple`, and the mutable
`list`. A list is an object on the heap: `.list a` is a reference to address `a`,
so aliasing (two names for one list, `out += page` extending in place) is the
heap's, as in CPython. Tuples hold values directly; their elements may be list
references.

`bool` is a subclass of `int` in Python: arithmetic and ordering treat `True` and
`False` as `1` and `0` (`Val.num?`).
-/

@[expose] public section

namespace Py

inductive Val where
  | none
  | bool (b : Bool)
  | int (z : Int)
  | str (s : String)
  | tuple (vs : List Val)
  /-- A reference to the list object at heap address `a`. -/
  | list (a : Nat)
  deriving Repr, Inhabited, BEq

/-- The heap: the elements of the list object at each address. Addresses are
indices; allocation appends, nothing is freed (no `del`, no observable
collection in the slice). -/
abbrev Heap := List (List Val)

namespace Val

/-- The integer value of an `int` or `bool` (Python's numeric tower restricted to
the slice); `none` for every other value. -/
def num? : Val → Option Int
  | .int z => some z
  | .bool b => some (if b then 1 else 0)
  | _ => Option.none

/-- `type(v).__name__`, as CPython prints it in messages. -/
def typeName : Val → String
  | .none => "NoneType"
  | .bool _ => "bool"
  | .int _ => "int"
  | .str _ => "str"
  | .tuple _ => "tuple"
  | .list _ => "list"

end Val

end Py
