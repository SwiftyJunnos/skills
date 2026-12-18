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

/-! Canonical rendering of results, matching `conformance/lhl_print.h` byte for
byte. Test harness only: not part of the semantics. -/

@[expose] public section

namespace Harness
open Cxx

def kindName : IntKind → String
  | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .i64 => "i64" | .i128 => "i128"
  | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64" | .u128 => "u128"

def hexByte (b : UInt8) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d[(b.toNat / 16)]!, d[(b.toNat % 16)]!]

partial def render : Val → String
  | .unit => "void"
  | .bool b => if b then "true" else "false"
  | .int k z => s!"{kindName k}:{z}"
  | .bytes bs => "b:" ++ String.join (bs.map hexByte)
  | .record n fs => n ++ "{" ++ ",".intercalate (fs.map render) ++ "}"
  | .seq _ vs => "[" ++ ",".intercalate (vs.map render) ++ "]"
  | .opt _ none => "none"
  | .opt _ (some v) => "some(" ++ render v ++ ")"
  | .omap _ _ es => "{" ++ ",".intercalate (es.map fun (k, v) => render k ++ ":" ++ render v) ++ "}"
  | .umap _ _ es => "{" ++ ",".intercalate (es.map fun (k, v) => render k ++ ":" ++ render v) ++ "}"
  | .uset _ es => "{" ++ ",".intercalate (es.map render) ++ "}"
  | .tfield _ b v => (if b then "set(" else "unset(") ++ render v ++ ")"
  | .f64 bits => "f64:" ++ String.join ((List.range 8).reverse.map fun i => hexByte (bits >>> (8 * i).toUInt64).toUInt8)

/-- The type of an exception as the C++ runtime prints it when the exception
is uncaught (`terminate called after throwing an instance of 'T'` in libstdc++,
`libc++abi: terminating ... uncaught exception of type T` in libc++): strip a
translated `throw`'s `throw ` prefix and a non-`std::exception` tag's
`nonstd ` prefix. -/
def exnRuntimeType (what : String) : String :=
  let s := if what.startsWith "throw " then (what.drop 6).toString else what
  if s.startsWith "nonstd " then (s.drop 7).toString else s

def outcome : Except Abrupt Val → String
  | .ok v => "OK " ++ render v
  | .error (.fault w) => s!"FAULT {w}"
  -- An uncaught exception terminates the program: `FAULT` and the type the
  -- C++ runtime prints (`tools/difftest.py` parses it from stderr).
  | .error (.exn w) => s!"FAULT {exnRuntimeType w}"
  | .error (.ub w) => s!"UB {w}"
  | .error (.stuck w) => s!"STUCK {w}"
  | .error .outOfFuel => "FUEL"
  | .error a => s!"ABRUPT {repr a}"

end Harness

namespace Harness
open Cxx

/-- Whether a rendered Lean outcome matches clang's: exactly, except that a
bare `FAULT` or `UB` on clang's side matches any `FAULT ...` or `UB ...` on
Lean's (an abort or a sanitizer report carries no type), and
`FAULT std::terminate` from a cleanup / `noexcept` termination matches any
`FAULT ...` (the C++ runtime prints the active exception's type on
termination). A typed `FAULT T` from an uncaught exception matches only
`FAULT T`. -/
def outcomeMatches (expected got : String) : Bool :=
  got == expected
    || (expected == "FAULT" && got.startsWith "FAULT")
    || (expected.startsWith "FAULT" && got == "FAULT std::terminate")
    || (expected == "UB" && got.startsWith "UB")

/-- The oracle numbered `seed`: choice `t` is digit `t` of `seed` in base 8
(a choice among `n` alternatives takes it modulo `n`). Seeds `0 .. 8^k - 1`
enumerate every sequence of `k` choices among at most 8 alternatives. -/
def oracleOf (seed : Nat) : Nat → Nat := fun t => seed / 8 ^ t % 8

/-- Run `f` under oracles `0 .. tries - 1` until an outcome matches
`expected` (the nondeterminism check: clang's outcome must be one the semantics
allows); print the matching outcome, or the first one if
none matches. -/
def search (P : Program) (L : Lib) (fuel : Nat) (f : String) (expected : String)
    (tries : Nat := 4096) : IO Unit := do
  let first := outcome (run P L fuel (oracleOf 0) f [])
  if outcomeMatches expected first then IO.println first; return
  for seed in [1:tries] do
    let r := outcome (run P L fuel (oracleOf seed) f [])
    if outcomeMatches expected r then IO.println r; return
  IO.println first

end Harness
