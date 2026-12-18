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

/-
  Completeness of the reference interpreter: every `BigStep` derivation is
  produced by some havoc oracle and enough fuel (`run_complete`), hence
  `bigStep_iff_run`.  Not in the opsem arm's scope: with it, `simp [run]`
  executes a derivation symbolically, which would hand over inversion for
  every command at once.

  Untrusted: everything here is proved against `LHL/Core.lean`.
-/
import LHL.Interp.Sound

namespace LHL.Interp

/-! ## Completeness -/

/-- `RunsTo F c σ o hs`: with oracle `hs` followed by any suffix, and any
    fuel from some point on, the run produces `o` and leaves exactly the
    suffix. -/
def RunsTo (F : ProcTable) (c : Cmd) (σ : State) (o : Except Fault Exit) (hs : List Int) :
    Prop :=
  ∃ n, ∀ m, n ≤ m → ∀ rest, run m F c σ (hs ++ rest) = .done (o, rest)

private theorem runsTo_base {F c σ o} (h : ∀ m rest, run (m + 1) F c σ rest = .done (o, rest)) :
    RunsTo F c σ o [] := by
  refine ⟨1, fun m hm rest => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact h m rest

theorem run_complete_aux {F : ProcTable} {c : Cmd} {σ : State} {o : Except Fault Exit}
    (h : BigStep F c σ o) : ∃ hs, RunsTo F c σ o hs := by
  induction h with
  | skip => exact ⟨[], runsTo_base fun m rest => by simp [run]⟩
  | lassign_ok he => exact ⟨[], runsTo_base fun m rest => by simp [run, he]⟩
  | lassign_err he => exact ⟨[], runsTo_base fun m rest => by simp [run, he]⟩
  | gassign_ok he => exact ⟨[], runsTo_base fun m rest => by simp [run, he]⟩
  | gassign_err he => exact ⟨[], runsTo_base fun m rest => by simp [run, he]⟩
  | store_ok hi hv h0 hl =>
    exact ⟨[], runsTo_base fun m rest => by simp [run, hi, hv, h0, hl]⟩
  | store_oob hi hv hb =>
    exact ⟨[], runsTo_base fun m rest => by simp [run, hi, hv, hb]⟩
  | store_err_idx hi => exact ⟨[], runsTo_base fun m rest => by simp [run, hi]⟩
  | store_err_val hi hv => exact ⟨[], runsTo_base fun m rest => by simp [run, hi, hv]⟩
  | havocL v =>
    refine ⟨[v], 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [run]
  | havocG v =>
    refine ⟨[v], 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [run]
  | assert_ok hb => exact ⟨[], runsTo_base fun m rest => by simp [run, hb]⟩
  | assert_false hb => exact ⟨[], runsTo_base fun m rest => by simp [run, hb]⟩
  | assert_err hb => exact ⟨[], runsTo_base fun m rest => by simp [run, hb]⟩
  | assume_ok hb => exact ⟨[], runsTo_base fun m rest => by simp [run, hb]⟩
  | assume_err hb => exact ⟨[], runsTo_base fun m rest => by simp [run, hb]⟩
  | ret => exact ⟨[], runsTo_base fun m rest => by simp [run]⟩
  | retv_ok he => exact ⟨[], runsTo_base fun m rest => by simp [run, he]⟩
  | retv_err he => exact ⟨[], runsTo_base fun m rest => by simp [run, he]⟩
  | call_err_args ha => exact ⟨[], runsTo_base fun m rest => by simp [run, ha]⟩
  | call_undef ha hp => exact ⟨[], runsTo_base fun m rest => by simp [run, ha, hp]⟩
  | call_err_body ha hp _ ih =>
    obtain ⟨hs, n, hn⟩ := ih
    refine ⟨hs, n + 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [run, ha, hp, hn m (by omega) rest]
  | call_ok ha hp _ ih =>
    obtain ⟨hs, n, hn⟩ := ih
    refine ⟨hs, n + 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [run, ha, hp, hn m (by omega) rest]
  | lcall_err_args ha => exact ⟨[], runsTo_base fun m rest => by simp [run, ha]⟩
  | lcall_undef ha hp => exact ⟨[], runsTo_base fun m rest => by simp [run, ha, hp]⟩
  | lcall_err_body ha hp _ ih =>
    obtain ⟨hs, n, hn⟩ := ih
    refine ⟨hs, n + 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [run, ha, hp, hn m (by omega) rest]
  | lcall_ok ha hp _ ih =>
    obtain ⟨hs, n, hn⟩ := ih
    refine ⟨hs, n + 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [run, ha, hp, hn m (by omega) rest]
  | @lcall_noval x p args σ vs proc e ha hp _ hnv ih =>
    obtain ⟨hs, n, hn⟩ := ih
    refine ⟨hs, n + 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    cases e with
    | ok σ' => simp [run, ha, hp, hn m (by omega) rest]
    | ret mv σ' =>
      cases mv with
      | none => simp [run, ha, hp, hn m (by omega) rest]
      | some v => simp [Exit.retVal] at hnv
  | seq_err _ ih =>
    obtain ⟨hs, n, hn⟩ := ih
    refine ⟨hs, n + 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [run, hn m (by omega) rest]
  | seq_ret _ ih =>
    obtain ⟨hs, n, hn⟩ := ih
    refine ⟨hs, n + 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [run, hn m (by omega) rest]
  | seq_ok _ _ ih₁ ih₂ =>
    obtain ⟨hs₁, n₁, hn₁⟩ := ih₁
    obtain ⟨hs₂, n₂, hn₂⟩ := ih₂
    refine ⟨hs₁ ++ hs₂, max n₁ n₂ + 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [run, List.append_assoc, hn₁ m (by omega) (hs₂ ++ rest)]
    exact hn₂ m (by omega) rest
  | ite_err hb => exact ⟨[], runsTo_base fun m rest => by simp [run, hb]⟩
  | ite_true hb _ ih =>
    obtain ⟨hs, n, hn⟩ := ih
    refine ⟨hs, n + 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [run, hb, hn m (by omega) rest]
  | ite_false hb _ ih =>
    obtain ⟨hs, n, hn⟩ := ih
    refine ⟨hs, n + 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [run, hb, hn m (by omega) rest]
  | while_err hb => exact ⟨[], runsTo_base fun m rest => by simp [run, hb]⟩
  | while_false hb => exact ⟨[], runsTo_base fun m rest => by simp [run, hb]⟩
  | while_true_ok hb _ _ ih₁ ih₂ =>
    obtain ⟨hs₁, n₁, hn₁⟩ := ih₁
    obtain ⟨hs₂, n₂, hn₂⟩ := ih₂
    refine ⟨hs₁ ++ hs₂, max n₁ n₂ + 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [run, hb, List.append_assoc, hn₁ m (by omega) (hs₂ ++ rest)]
    exact hn₂ m (by omega) rest
  | while_true_ret hb _ ih =>
    obtain ⟨hs, n, hn⟩ := ih
    refine ⟨hs, n + 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [run, hb, hn m (by omega) rest]
  | while_true_err hb _ ih =>
    obtain ⟨hs, n, hn⟩ := ih
    refine ⟨hs, n + 1, fun m hm rest => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [run, hb, hn m (by omega) rest]

/-- Completeness: every derivation is a run, for some havoc oracle `hs`
    and all fuel from some `n` on; the oracle is consumed exactly. -/
theorem run_complete {F : ProcTable} {c : Cmd} {σ : State} {o : Except Fault Exit}
    (h : BigStep F c σ o) : ∃ hs n, ∀ m, n ≤ m → run m F c σ hs = .done (o, []) := by
  obtain ⟨hs, n, hn⟩ := run_complete_aux h
  exact ⟨hs, n, fun m hm => by simpa using hn m hm []⟩

/-- `BigStep` is exactly the set of terminating runs. -/
theorem bigStep_iff_run {F : ProcTable} {c : Cmd} {σ : State} {o : Except Fault Exit} :
    BigStep F c σ o ↔ ∃ n hs hs', run n F c σ hs = .done (o, hs') := by
  constructor
  · intro h
    obtain ⟨hs, n, hn⟩ := run_complete h
    exact ⟨n, hs, [], hn n (Nat.le_refl n)⟩
  · rintro ⟨n, hs, hs', h⟩
    exact run_sound h

end LHL.Interp
