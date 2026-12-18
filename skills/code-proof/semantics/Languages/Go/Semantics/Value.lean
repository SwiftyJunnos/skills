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
# Values of the Go slice

Go 1.27.2 (gc, linux/amd64; `Languages/Go/oracle.toml`). The slice has `int`
(64-bit two's complement on the pinned target; arithmetic wraps, `Int.bmod`
into `[-2^63, 2^63)`), `bool` and `[]int`.

Values are immutable trees: nothing in the slice writes through a reference
that another live value can observe (the frontend's ownership discipline,
`Languages/Go/README.md`, "Aliasing"). A slice is its elements and, when it
is known, the rest of its backing array up to its capacity (`spare`): the
elements `s[len(s):cap(s)]` that reslicing beyond the length exposes. After an
`append` that reallocates, the capacity is chosen by the compiler (escape
analysis may give a small non-escaping backing array a 32-byte stack buffer,
capacity 4, where the runtime's growth rule gives 1), so it is unknown: a slice
carries the known prefix of its spare elements and whether that prefix is all
of them (`exact`); reslicing beyond the known part of an inexact slice is
`stuck`, never a guess.
-/

@[expose] public section

namespace Go

/-- `int` on the pinned target is 64 bits wide (`unsafe.Sizeof(int(0)) == 8`). -/
def intBits : Nat := 64

/-- Two's complement wrap-around into `int`'s range (Go spec, "Integer overflow":
"the result is computed modulo 2^n"; no panic, no undefined behaviour). -/
def wrap (z : Int) : Int := Int.bmod z (2 ^ intBits)

def minInt : Int := -(2 ^ (intBits - 1))
def maxInt : Int := 2 ^ (intBits - 1) - 1

inductive Val where
  | int (z : Int)
  | bool (b : Bool)
  /-- A `[]int`: its elements `xs`, a known prefix `spare` of
  `s[len(s):cap(s)]`, and whether that prefix is the whole of it. -/
  | slice (xs : List Int) (spare : List Int) (exact : Bool)
  deriving Repr, Inhabited, BEq, DecidableEq

end Go
