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
# Values of the Java slice

Temurin OpenJDK 25.0.4.1 (`Languages/Java/oracle.toml`), `--release 25`. The slice has
the primitive types `int` (32-bit) and `long` (64-bit), two's-complement with
wrapping `+` and `-` (JLS 15.18.2), `boolean`, the box `Long` (nullable), lists of
`Long` (`java.util.List<Long>`: `ArrayList` objects and `ArrayList.SubList` views),
and records declared in the program.

A `Long` value is `.long z` (a box) or `.null`. Box identity is not modelled: the
frontend rejects `==`/`!=` between two boxes (whose result depends on the box
cache, `-XX:AutoBoxCacheMax`, and differs between `Long` and `Integer`), so nothing
in the slice observes it. Lists and records are objects on the heap: `.ref a` is a
reference to address `a`, so identity and aliasing are the heap's.
-/

@[expose] public section

namespace Java

inductive Val where
  | int (z : Int)
  | long (z : Int)
  | bool (b : Bool)
  | null
  /-- A reference to the object at heap address `a`. -/
  | ref (a : Nat)
  deriving Repr, Inhabited, BEq, DecidableEq

/-- Heap objects (`java.util.ArrayList` and its `SubList`, JDK 25 sources at the
pinned tag, `src/java.base/share/classes/java/util/ArrayList.java`). -/
inductive Obj where
  /-- An `ArrayList`: its elements and its `modCount`. -/
  | alist (elems : List Val) (mod : Nat)
  /-- `ArrayList.SubList`: a view of `root`'s elements `[offset, offset + size)`,
  with the `parent` view it was taken from (`none`: taken from `root`), and the
  `modCount` it expects `root` to have (a mismatch is a structural change of
  `root` not made through this view: `ConcurrentModificationException`). -/
  | sub (root : Nat) (parent : Option Nat) (offset size mod : Nat)
  /-- An instance of record `cls`, its component values in declaration order. -/
  | record (cls : String) (fields : List Val)
  deriving Repr, Inhabited, BEq

/-- The heap: allocation appends; nothing is freed. -/
abbrev Heap := List Obj

def two32 : Int := 4294967296
def two64 : Int := 18446744073709551616

/-- The `int` with the low 32 bits of `z` (JLS 4.2.2, 5.1.3). -/
def wrap32 (z : Int) : Int := (z + 2147483648) % two32 - 2147483648

/-- The `long` with the low 64 bits of `z`. -/
def wrap64 (z : Int) : Int := (z + 9223372036854775808) % two64 - 9223372036854775808

/-- `modCount` is an `int` incremented with wrapping; only equality is observed,
so counting modulo 2^32 is exact. -/
def bumpMod (m : Nat) : Nat := (m + 1) % 4294967296

end Java
