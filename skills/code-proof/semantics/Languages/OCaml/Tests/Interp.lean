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

public import OCaml.Semantics.Interp
meta import OCaml.Semantics.Interp

@[expose] public section

namespace OCamlTests
open OCaml
def i (z : Int) : Expr := .const (.int z)
def p : Program := { funcs := [{name := "f", params := [.var 0], types := [.int], ret := .int, body := .prim .add [.var 0, i 1]}] }
def isInt (r : Except Abrupt Val) (z : Int) : Bool := match r with | .ok (.int n) => n == z | _ => false
example : isInt (run p 100 1000 "f" [.int intMax]) intMin = true := by decide +kernel
example : isInt ((evalPrim .div [.int (-7), .int 2]).run.run' { steps := 100 }) (-3) = true := by decide +kernel
example : isInt ((evalPrim .div [.int intMin, .int (-1)]).run.run' { steps := 100 }) intMin = true := by decide +kernel
#guard match (evalPrim .nth [.list [], .int (-1)]).run.run' { steps := 100 } with
  | .error (.exc "Invalid_argument" [.message "List.nth"]) => true
  | _ => false
/-! Strings slice: the stuck runs the oracle cannot show (the native code
reads or writes out of bounds, or a buffer after `Bytes.unsafe_to_string`). -/
def stuck? (r : Except Abrupt Val) : Bool := match r with | .error (.stuck _) => true | _ => false
def runM (m : M Val) (h : Heap := []) : Except Abrupt Val := m.run.run' { steps := 1000, heap := h }
#guard stuck? (runM (evalPrim .strUnsafeGet [.str [97], .int 1]))
#guard stuck? (runM (evalPrim .strUnsafeGet [.str [97], .int (-1)]))
#guard !stuck? (runM (evalPrim .strUnsafeGet [.str [97], .int 0]))
#guard stuck? (runM (evalPrim .bytesUnsafeGet [.loc 0, .int 0]) [[.uninit]])
-- intconv slice: an unwritten byte converts to the state's junk byte (default 0), not stuck.
#guard match runM (evalPrim .bytesToString [.loc 0]) [[.int 97, .uninit]] with | .ok (.str [97, 0]) => true | _ => false
#guard match (evalPrim .bytesToString [.loc 0]).run.run' { steps := 1000, heap := [[.int 97, .uninit]], junk := fun _ i => 300 + i } with
  | .ok (.str [97, 45]) => true | _ => false
#guard stuck? (runM (evalPrim .bytesToString [.loc 0]) [[.int 97, .frozen]])
#guard stuck? (runM (evalPrim .bytesUnsafeSet [.loc 0, .int 0, .int 98]) [[.frozen]])
#guard stuck? (runM (evalPrim .bytesUnsafeSet [.loc 0, .int 1, .int 98]) [[.int 97]])
#guard stuck? (runM (evalPrim .arrUnsafeGet [.loc 0, .int 2]) [[.int 1, .int 2]])
#guard stuck? (runM (evalPrim .blitString [.str [1, 2], .int 1, .loc 0, .int 0, .int 2]) [[.uninit, .uninit]])
#guard stuck? (runM (evalPrim .blitString [.str [1, 2], .int 0, .loc 0, .int 0, .int 2]) [[.uninit, .frozen]])
#guard stuck? (runM (evalPrim .blitString [.str [1, 2], .int 0, .loc 0, .int 0, .int (-1)]) [[.uninit]])
#guard stuck? (runM (evalPrim .unsafeChr [.int 256]))
#guard match runM (do let b ← evalPrim .bytesCreate [.int 2]
                      let _ ← evalPrim .blitString [.str [104, 105], .int 0, b, .int 0, .int 2]
                      let s ← evalPrim .bytesToString [b]
                      let _ ← evalPrim .bytesUnsafeSet [b, .int 0, .int 0]
                      pure s) with
  | .error (.stuck _) => true | _ => false
#guard match runM (do let b ← evalPrim .bytesCreate [.int 2]
                      let _ ← evalPrim .blitString [.str [104, 105], .int 0, b, .int 0, .int 2]
                      evalPrim .bytesToString [b]) with
  | .ok (.str [104, 105]) => true | _ => false
/-! Sort slice: caml_array_blit's stuck runs (no runtime checks) and its
memmove semantics on one array; caml_string_compare. -/
def heapOf (m : M Val) (h : Heap) : Option Heap :=
  match (m.run.run { steps := 1000, heap := h }) with | (.ok _, s) => some s.heap | _ => none
#guard stuck? (runM (evalPrim .arrBlit [.loc 0, .int 1, .loc 0, .int 0, .int 2]) [[.int 1, .int 2]])
#guard stuck? (runM (evalPrim .arrBlit [.loc 0, .int 0, .loc 1, .int 1, .int 2]) [[.int 1, .int 2], [.int 3, .int 4]])
#guard stuck? (runM (evalPrim .arrBlit [.loc 0, .int 0, .loc 0, .int 0, .int (-1)]) [[.int 1]])
#guard stuck? (runM (evalPrim .arrBlit [.loc 0, .int (-1), .loc 0, .int 0, .int 1]) [[.int 1]])
#guard stuck? (runM (evalPrim .arrBlit [.loc 0, .int 0, .loc 1, .int 0, .int 1]) [[.int 1]])
#guard heapOf (evalPrim .arrBlit [.loc 0, .int 0, .loc 0, .int 1, .int 2]) [[.int 1, .int 2, .int 3]] == some [[.int 1, .int 1, .int 2]]
#guard heapOf (evalPrim .arrBlit [.loc 0, .int 1, .loc 0, .int 0, .int 2]) [[.int 1, .int 2, .int 3]] == some [[.int 2, .int 3, .int 3]]
#guard heapOf (evalPrim .arrBlit [.loc 0, .int 2, .loc 0, .int 0, .int 0]) [[.int 1]] == none
#guard heapOf (evalPrim .arrBlit [.loc 0, .int 1, .loc 0, .int 1, .int 0]) [[.int 1]] == some [[.int 1]]
#guard match runM (evalPrim .compare [.str [97], .str [97, 0]]) with | .ok (.int (-1)) => true | _ => false
#guard match runM (evalPrim .compare [.str [255], .str [97, 0]]) with | .ok (.int 1) => true | _ => false
#guard match runM (evalPrim .compare [.str [], .str []]) with | .ok (.int 0) => true | _ => false
/-! Intconv slice (`--intconv`): kernel checks of the stuck runs and edge values. -/
#guard stuck? (runM (evalPrim (.lsrN 32) [.int 5, .int 32]))
#guard stuck? (runM (evalPrim (.asrN 64) [.int 5, .int (-1)]))
#guard stuck? (runM (evalPrim (.clz 32) [.int 0]))
#guard stuck? (runM (evalPrim (.clz 64) [.int 0]))
#guard match runM (evalPrim (.clz 63) [.int 0]) with | .ok (.int 63) => true | _ => false
#guard match runM (evalPrim (.clz 63) [.int (-1)]) with | .ok (.int 0) => true | _ => false
#guard match runM (evalPrim (.clz 32) [.int 1]) with | .ok (.int 31) => true | _ => false
#guard match runM (evalPrim (.clz 64) [.int (-1)]) with | .ok (.int 0) => true | _ => false
#guard stuck? (runM (evalPrim (.format 63) [.str [37, 53, 100], .int 1]))
#guard stuck? (runM (evalPrim (.scanHex 63) [.str []]))
#guard stuck? (runM (evalPrim (.scanHex 63) [.str [95, 49]]))
#guard match runM (evalPrim (.scanHex 32) [.str [102, 102, 102, 102, 102, 102, 102, 102]]) with | .ok (.int (-1)) => true | _ => false
#guard match runM (evalPrim (.format 63) [.str [37, 120], .int (-1)]) with
  | .ok (.str s) => s == "7fffffffffffffff".toList.map Char.toNat | _ => false
#guard parseIntnat 63 ("-0x7fffffffffffffff".toList.map Char.toNat) == some 1
#guard parseIntnat 32 ("-2147483649".toList.map Char.toNat) == none
#guard parseIntnat 64 ("0u18446744073709551615".toList.map Char.toNat) == some (-1)
#guard stuck? (runM (evalPrim .lexEngine [.tuple [.str [], .str [], .str [], .str [], .str []], .int 0, .loc 0])
  [[.unit, .loc 1, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0, .bool true, .unit, .unit, .unit], []])
end OCamlTests
