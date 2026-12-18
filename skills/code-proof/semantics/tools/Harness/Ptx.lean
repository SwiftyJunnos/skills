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

public import Ptx.Semantics.Interp
meta import Ptx.Semantics.Interp

/-! Canonical rendering of PTX outcomes, matching
`Languages/Ptx/Conformance/oracle/oracle.py` byte for byte, under the launch protocol of
`Languages/Ptx/oracle.toml`: one block of one thread; parameter 0 is the output buffer of
`out_words` 32-bit words filled with `out_fill`, the others 32-bit scalars. The outcome
is the buffer's words `OK [w0,...,w15]` (unsigned decimal), or `EXC ub`, `EXC launch`.
Test harness only: not part of the semantics. -/

@[expose] public section

namespace Harness.Ptx
open _root_.Ptx

/-- The output buffer's address (any 16-byte aligned value: the slice observes an
address only through accesses to the buffer). -/
def outBase : UInt64 := 0x10000

def outWords : Nat := 16

def outFill : UInt32 := 0xAAAAAAAA

/-- The launch of a case: the output buffer and the scalar arguments. -/
def caseLaunch (args : List UInt32) : Launch where
  grid := 1
  block := 1
  params := bytesOfNat outBase.toNat 8 :: args.map fun a => bytesOfNat a.toNat 4
  mem := [{ base := outBase,
            bytes := ((List.replicate outWords outFill).flatMap fun w => bytesOfNat w.toNat 4).toArray }]

def outcome : Except Abrupt (List Alloc) → String
  | .ok mem => "OK [" ++ ",".intercalate
      (((mem.head?.map (·.bytes.toList)).getD []) |> wordsOf |>.map fun w => toString w.toNat)
      ++ "]"
  | .error (.ub _) => "EXC ub"
  | .error (.launch _) => "EXC launch"
  | .error .outOfFuel => "FUEL"
  | .error (.stuck w) => "STUCK " ++ w

/-- The oracle numbered `seed`: choice `t` is digit `t` of `seed` in base 3
(every choice of the slice is among at most 3 alternatives). -/
def oracleOf (seed : Nat) : Nat → Nat := fun t => seed / 3 ^ t % 3

/-- The NaN results the harness runs with: the canonical NaN, the one NVIDIA GPUs return.
The semantics allows any NaN; a comparison that is exact on NaN results can only report a
divergence the semantics allows, never miss one (`Conformance/difftest.py` compares the
floating-point outputs it knows of up to NaN-ness). -/
def nanChoice : String → List UInt32 → UInt32 := fun _ _ => F32.canonicalNaN

/-- The most choice points a search enumerates (`3 ^ maxChoices` runs). -/
def maxChoices : Nat := 9

/-- Print the outcome of the run whose choices reproduce `expected`, or the
first run's outcome if none does (as `Harness/Render.lean`'s `search` does for C++). `ex2` is the
GPU's `ex2.approx.ftz.f32` as the case records it. -/
def search (P : Program) (fuel : Nat) (ex2 : UInt32 → UInt32) (f : String)
    (args : List UInt32) (expected : String) : IO Unit := do
  let L := caseLaunch args
  let first := outcome (launch P fuel (oracleOf 0) ex2 nanChoice f L)
  let k := choices P fuel ex2 nanChoice f L
  if first == expected || k == 0 then IO.println first; return
  if k > maxChoices then IO.println s!"STUCK {k} choice points, more than {maxChoices}"; return
  for seed in [1:3 ^ k] do
    let r := outcome (launch P fuel (oracleOf seed) ex2 nanChoice f L)
    if r == expected then IO.println r; return
  IO.println first

/-! ## Launches declared by a conformance program (`Conformance/oracle/spec.py`) -/

/-- A field of a by-value byte-array parameter. -/
inductive Field where
  | ptr (buf : Nat)
  | u64 (v : UInt64)
  | b32 (v : UInt32)

inductive PSpec where
  | buf (i : Nat)
  | b32 (v : UInt32)
  | u64 (v : UInt64)
  | bytes (n : Nat) (fields : List (Field × Nat))

/-- Buffer `i`'s address: 1 MiB apart, so that no two overlap (buffers are at most
64 KiB). -/
def bufBase (i : Nat) : UInt64 := (0x100000 * (i + 1)).toUInt64

def fieldBytes : Field → List UInt8
  | .ptr i => bytesOfNat (bufBase i).toNat 8
  | .u64 v => bytesOfNat v.toNat 8
  | .b32 v => bytesOfNat v.toNat 4

def paramOf : PSpec → List UInt8
  | .buf i => bytesOfNat (bufBase i).toNat 8
  | .b32 v => bytesOfNat v.toNat 4
  | .u64 v => bytesOfNat v.toNat 8
  | .bytes n fs => fs.foldl (fun acc (f, off) =>
      let fb := fieldBytes f
      (acc.take off) ++ fb ++ (acc.drop (off + fb.length))) (List.replicate n 0)

def specLaunch (grid block : Nat) (bufs : List (List UInt32)) (params : List PSpec) : Launch where
  grid := grid
  block := block
  params := params.map paramOf
  mem := bufs.zipIdx.map fun (ws, i) =>
    { base := bufBase i, bytes := (ws.flatMap fun w => bytesOfNat w.toNat 4).toArray }

/-- A word of format `fmt` (`spec.py`'s `fmt`) with a NaN replaced by the canonical NaN:
`f32` and `bf16x2` words are compared up to NaN-ness, the others exactly. -/
def normWord (fmt : String) (w : UInt32) : UInt32 :=
  let bf (h : UInt16) : UInt16 := if BF16.isNaN h then BF16.canonicalNaN else h
  if fmt == "f32" then (if F32.isNaN w then F32.canonicalNaN else w)
  else if fmt == "bf16x2" then ((bf (w >>> 16).toUInt16).toUInt32 <<< 16) ||| (bf w.toUInt16).toUInt32
  else w

/-- The outcome as `spec.render` prints it, the words normalised as `spec.normalize` does. -/
def specOutcome (names : List String) (fmts : List (List String)) :
    Except Abrupt (List Alloc) → String
  | .ok mem => "OK " ++ " ".intercalate (((names.zip fmts).zip mem).map fun ((n, fs), a) =>
      n ++ "=[" ++ ",".intercalate (((wordsOf a.bytes.toList).zip fs).map fun (w, f) =>
        toString (normWord f w).toNat) ++ "]")
  | .error (.launch _) => "EXC launch"
  | .error (.ub _) => "EXC ub"
  | .error .outOfFuel => "FUEL"
  | .error (.stuck w) => "STUCK " ++ w

/-- `ex2` from the oracle's table; an input outside it gives a value no table holds. -/
def ex2Of (table : List (UInt32 × UInt32)) (w : UInt32) : UInt32 :=
  (table.lookup w).getD 0xDEADBEEF

/-- Print the outcome of the run whose choices reproduce `expected`, or the first run's
outcome if none does, for a launch declared by a conformance program; without a recorded
outcome (`expected = ""`), the first run's and its number of choice points. -/
def runSpec (P : Program) (f : String) (grid block : Nat) (names : List String)
    (fmts : List (List String)) (bufs : List (List UInt32)) (params : List PSpec)
    (table : List (UInt32 × UInt32))
    (expected : String) (fuel : Nat := 100000) : IO Unit := do
  let L := specLaunch grid block bufs params
  let ex2 := ex2Of table
  let first := specOutcome names fmts (launch P fuel (oracleOf 0) ex2 nanChoice f L)
  let k := choices P fuel ex2 nanChoice f L
  -- No recorded outcome: the first run's, with the number of choice points if any.
  if expected == "" then
    IO.println (if k == 0 then first else s!"{first} choices={k}"); return
  if first == expected || k == 0 then IO.println first; return
  if k > maxChoices then IO.println s!"STUCK {k} choice points, more than {maxChoices}"; return
  for seed in [1:3 ^ k] do
    let r := specOutcome names fmts (launch P fuel (oracleOf seed) ex2 nanChoice f L)
    if r == expected then IO.println r; return
  IO.println first

#guard paramOf (.bytes 16 [(.u64 5, 8)]) == [0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0]
#guard specOutcome ["a"] [["b32"]] (.ok [{ base := 0, bytes := #[1, 0, 0, 0] }]) == "OK a=[1]"
#guard normWord "f32" 0xFFC00001 == F32.canonicalNaN && normWord "b32" 0xFFC00001 == 0xFFC00001
#guard normWord "bf16x2" 0xFFC13F80 == 0x7FFF3F80 && normWord "f32" 0x7F800000 == 0x7F800000

#guard outcome (.ok [{ base := 0, bytes := #[0, 0, 0, 0, 255, 255, 255, 255] }]) ==
  "OK [0,4294967295]"
#guard outcome (.error (.ub "x")) == "EXC ub"

end Harness.Ptx
