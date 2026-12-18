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

public import C.Lib.Std
meta import C.Lib.Std

/-! Unit tests of the union object representation (`CLib.uget`, `CLib.uset`),
each against the pinned clang 21.1.0 on x86-64 (little endian; measured with
the programs of `Conformance/handwritten/unions.c`). -/

@[expose] public section

namespace CTests.Unions
open Cxx CLib

/-- The member read, `none` for an access outside the object. -/
def get (k : IntKind) (bs : List Val) (off : Int) : Option (Option Int) :=
  (uget k bs off).toOption

def none8 (n : Nat) : List Val := List.replicate n (.opt (.int .u8) none)

-- union { uint64_t all; struct { uint32_t low, high; } s; }: low = 1, high = 2
#guard (do
  let a ← uset .u32 (none8 8) 1 0 0 8
  let b ← uset .u32 a 2 4 0 8
  pure (get .u64 b 0)) == some (some (some 0x200000001))
-- int32 -1 read as uint16 halves
#guard (do
  let a ← uset .i32 (none8 4) (-1) 0 0 4
  pure (get .u16 a 2, get .i16 a 0)) == some (some (some 0xffff), some (some (-1)))
-- a byte never written: none (ub)
#guard (do
  let a ← uset .u32 (none8 8) 7 0 0 4
  pure (get .u64 a 0)) == some (some none)
-- int8 from the low byte of 0x80: -128
#guard (do
  let a ← uset .u32 (none8 4) 0x180 0 0 4
  pure (get .i8 a 0)) == some (some (some (-128)))
-- outside the object: an error (stuck), never a value
#guard get .u32 (none8 4) 2 == none
#guard uset .u32 (none8 4) 0 1 0 4 == none
-- 6.2.6.1p7: a store to a 2-byte member makes the other bytes of a
-- 4-byte one unspecified (never written), its low half kept
#guard (do
  let a ← uset .u32 (none8 4) 0x12345678 0 0 4
  let b ← uset .u16 a 0x9999 0 0 2
  pure (get .u32 b 0, get .u16 b 0)) == some (some none, some (some 0x9999))

-- 6.2.6.1p6: a store into a struct member makes its padding bytes
-- unspecified (never written): union { uint64_t q; struct { uint32_t v;
-- uint8_t tag; } s; } (padding bytes 5..7) after q = -1 and s.tag = 1
#guard (do
  let a ← uset .u64 (none8 8) (-1) 0 0 8
  let b ← uset .u8 a 1 4 0 8
  let c ← uclear b 5 3
  pure (get .u64 c 0, get .u32 c 0, get .u8 c 4, get .u8 c 5)) ==
  some (some none, some (some 0xffffffff), some (some 1), some none)
-- the cleared range stays inside the object
#guard uclear (none8 4) 3 2 == none
#guard (uclear (none8 4) 0 4).map List.length == some 4

end CTests.Unions
