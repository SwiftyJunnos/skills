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

public import Proofs.Erasure
public import Proofs.Held
public import Rust.Lib.F64

/-! The ghost trace for the Rust library tables (`rustLib`, and `rustLibF64` over
FloatLib): they keep and ignore the trace (`Proofs.Ghost`, `Proofs.Erasure`) and the held
closures (`Proofs.Held`).
Kept apart so that only proofs about Rust translations import FloatLib. -/

@[expose] public section

namespace Proofs
open Cxx

theorem rustLib_keeps : ∀ f args, Keeps (CxxLib.rustLib f args) := by
  intro f args
  unfold CxxLib.rustLib
  split
  · unfold CxxLib.Rust.lib; keeps_leaf
  · unfold CxxLib.Rust.option; keeps_leaf
  · keeps_leaf

theorem rustLib_sim : ∀ f args, Sim (CxxLib.rustLib f args) (CxxLib.rustLib f args) := by
  intro f args
  unfold CxxLib.rustLib
  split
  · unfold CxxLib.Rust.lib; sim_leaf
  · unfold CxxLib.Rust.option; sim_leaf
  · sim_leaf

theorem rustLib_events {P : Program} {n : Nat} {st : Stmt} {o : Nat → Nat} {s s' : St}
    {r : Except Abrupt Unit} (h : runM (exec P CxxLib.rustLib n st) o s = (r, s')) :
    s'.events = s.events := exec_events rustLib_keeps h

theorem rustLib_keepsHeld : ∀ f args, KeepsHeld (CxxLib.rustLib f args) := by
  intro f args
  unfold CxxLib.rustLib
  split
  · unfold CxxLib.Rust.lib; keepsHeld_leaf
  · unfold CxxLib.Rust.option; keepsHeld_leaf
  · keepsHeld_leaf

instance : LibKeepsHeld CxxLib.rustLib := ⟨rustLib_keepsHeld⟩

theorem rustLibF64_keeps : ∀ f args, Keeps (CxxLib.rustLibF64 f args) := by
  intro f args
  unfold CxxLib.rustLibF64
  split
  · unfold CxxLib.F64.lib; keeps_leaf <;> (unfold CxxLib.F64.rustMax; keeps_leaf)
  · exact rustLib_keeps f args

theorem rustLibF64_sim : ∀ f args, Sim (CxxLib.rustLibF64 f args) (CxxLib.rustLibF64 f args) := by
  intro f args
  unfold CxxLib.rustLibF64
  split
  · unfold CxxLib.F64.lib; sim_leaf <;> (unfold CxxLib.F64.rustMax; sim_leaf)
  · exact rustLib_sim f args

theorem rustLibF64_events {P : Program} {n : Nat} {st : Stmt} {o : Nat → Nat} {s s' : St}
    {r : Except Abrupt Unit} (h : runM (exec P CxxLib.rustLibF64 n st) o s = (r, s')) :
    s'.events = s.events := exec_events rustLibF64_keeps h

theorem rustLibF64_keepsHeld : ∀ f args, KeepsHeld (CxxLib.rustLibF64 f args) := by
  intro f args
  unfold CxxLib.rustLibF64
  split
  · unfold CxxLib.F64.lib; keepsHeld_leaf <;> (unfold CxxLib.F64.rustMax; keepsHeld_leaf)
  · exact rustLib_keepsHeld f args

instance : LibKeepsHeld CxxLib.rustLibF64 := ⟨rustLibF64_keepsHeld⟩

end Proofs
