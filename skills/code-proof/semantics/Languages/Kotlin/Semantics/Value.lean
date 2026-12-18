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
# Values of the Kotlin slice

Kotlin/JVM 2.4.21 on Temurin 25.0.4.1+1 (`Languages/Kotlin/oracle.toml`). The slice
has `Int` (32-bit) and `Long` (64-bit), two's-complement with wrapping `+` and `-`
(the JVM's `iadd`/`ladd`), `Boolean`, their nullable forms (`Long?`, a box or
`null`), `List<Long>`, `Pair<A, B>` and `Unit`.

Lists are values: the frontend admits no operation that mutates a list another
name can see. A `List<Long>` value is never backed by a mutable list (a
`MutableList` lives only in a local `val` initialised with a fresh list, is read
only through its methods, and leaves only as a copy: `Frontend/kt2lhl.py`), so a
`subList` view of it is indistinguishable from a copy, except through the class
of the list object, which decides some exception classes. `LKind` keeps that
class where the slice can observe it.

Box identity (`===`) is rejected; `==` on numbers is `equals`, by value.
-/

@[expose] public section

namespace Kotlin

/-- The JVM class of a list object, where it decides an outcome of the slice. -/
inductive LKind where
  /-- `java.util.ArrayList`, its `SubList`, `AbstractList`'s `(RandomAccess)SubList`,
  `Collections.SingletonList`: `get` checks with `Objects.checkIndex`
  (`IndexOutOfBoundsException`), `subList` with `AbstractList.subListRangeCheck`. -/
  | std
  /-- `java.util.Arrays$ArrayList` (`listOf(a, b, ...)`): `get` indexes the
  backing array directly (`ArrayIndexOutOfBoundsException`). -/
  | arrays
  /-- `kotlin.collections.EmptyList` (`emptyList()`, `listOf()`, `toList()` of an
  empty list): `get` throws `IndexOutOfBoundsException`; `subList(0, 0)` is the
  list itself, any other `subList` `IndexOutOfBoundsException`. -/
  | empty
  deriving Repr, Inhabited, DecidableEq

inductive Val where
  | int (z : Int)
  | long (z : Int)
  | bool (b : Bool)
  | null
  | unit
  /-- A `List<Long>`: its class and its elements (non-null `Long`s). -/
  | list (k : LKind) (xs : List Int)
  | pair (a b : Val)
  deriving Repr, Inhabited, DecidableEq

def two32 : Int := 4294967296
def two64 : Int := 18446744073709551616

/-- The `Int` with the low 32 bits of `z`. -/
def wrap32 (z : Int) : Int := (z + 2147483648) % two32 - 2147483648

/-- The `Long` with the low 64 bits of `z`. -/
def wrap64 (z : Int) : Int := (z + 9223372036854775808) % two64 - 9223372036854775808

/-- The class of a list made by `toList()` (`_Collections.kt`: size 0 `emptyList()`,
size 1 `listOf(e)`, a `SingletonList`, else an `ArrayList` copy). -/
def toListKind (xs : List Int) : LKind := if xs.isEmpty then .empty else .std

end Kotlin
