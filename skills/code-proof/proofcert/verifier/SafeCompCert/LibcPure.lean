/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.LibcExtSpec

/-!
# Pure `int`-valued external functions

Shared by `<ctype.h>` (`tolower`, `toupper`, `LibcCtype`) and
`<arpa/inet.h>` (`ntohl`, `ntohs`, `htonl`, `htons`, `LibcByteOrder`): a
function of one integer argument that reads and writes no memory and emits
no event, given by a partial function `fn : I32 → Option I32`.

`PureSem fn`: the argument is `Vint a`, `fn a = some r`, the result is
`Vint r`, the memory is unchanged, no event.  When `fn a = none` (an argument
outside the domain C defines) or the argument is not a `Vint`, there is no
transition: the call is stuck.

Results:

* `pureSem_props`: `FunPropsDet (PureSem fn) sg` for any signature whose result
  type accepts every value `fn` returns (`hty`);
* `pureExec` with `pureExec_sound` / `pureExec_complete` (exact, no fuel).
-/

namespace SafeCompCert
namespace LibcPure

open CompCert
open ExternalDeterminacy
open LibcExtSpec

/-- The relational specification of a pure function of one integer. -/
inductive PureSem (fn : I32 → Option I32) (ge : Senv) :
    List Val → Mem → Trace → Val → Mem → Prop where
  | intro (a r : I32) (m : Mem) : fn a = some r → PureSem fn ge [.Vint a] m E0 (.Vint r) m

theorem pureSem_props (fn : I32 → Option I32) (sg : Signature)
    (hty : ∀ a r, fn a = some r → Val.hasRettype (.Vint r) sg.sigRes = true) :
    FunPropsDet (PureSem fn) sg where
  nextblock := by
    intro _ _ _ _ _ _ h; cases h; exact Nat.le_refl _
  inject := by
    intro ge₁ ge₂ vargs₁ m₁ t vres₁ m₂ f m₁' vargs₂ _ hcall hm hargs hwf hwf'
    cases hcall with
    | intro a r m hr =>
    cases hargs with
    | cons hc hnil =>
    cases hnil
    cases hc
    exact ⟨f, _, m₁', .intro a r m₁' hr, .int _, hm,
      Mem.unchangedOn_refl _ _, Mem.unchangedOn_refl _ _, MemInj.incr_refl f,
      injectSeparated_refl f m₁ m₁', hwf, hwf'⟩
  preservesWf := by
    intro _ _ _ _ _ _ h hw; cases h; exact hw
  wellTyped := by
    intro _ _ _ _ _ _ h; cases h with
    | intro a r m hr => exact hty a r hr
  maxPerm := by
    intro _ _ _ _ _ _ h _ _ _ _ hp; cases h; exact hp
  readonly := by
    intro _ _ _ _ _ _ _ _ _ _ h _ _ hl _; cases h; exact hl
  memExtends := by
    intro ge args m₁ t res m₂ m₁' targs hcall hext hargs
    cases hcall with
    | intro a r m hr =>
    cases hargs with
    | cons hc hnil =>
    cases hnil
    cases hc
    exact ⟨_, m₁', .intro a r m₁' hr, .refl _, hext⟩
  singleEvents := by
    intro _ _ _ _ _ _ h; cases h; simp [E0]
  determinate := by
    intro _ _ _ _ _ _ _ _ _ h₁ h₂
    cases h₁ with
    | intro a r m hr =>
    cases h₂ with
    | intro _ r' _ hr' =>
    rw [hr] at hr'
    cases hr'
    exact ⟨rfl, rfl, rfl⟩

/-- The executable version. -/
def pureExec (fn : I32 → Option I32) (vargs : List Val) (m : Mem) : Option (Val × Mem) :=
  match vargs with
  | [.Vint a] => (fn a).map (fun r => (.Vint r, m))
  | _ => none

theorem pureExec_sound {fn : I32 → Option I32} {vargs : List Val} {m : Mem} {v : Val}
    {m' : Mem} (h : pureExec fn vargs m = some (v, m')) (ge : Senv) :
    PureSem fn ge vargs m E0 v m' := by
  unfold pureExec at h
  split at h
  · rename_i a
    cases hr : fn a with
    | none => rw [hr] at h; cases h
    | some r =>
        rw [hr] at h
        cases h
        exact .intro a r m hr
  · cases h

theorem pureExec_complete {fn : I32 → Option I32} {ge : Senv} {vargs : List Val} {m : Mem}
    {t : Trace} {v : Val} {m' : Mem} (h : PureSem fn ge vargs m t v m') :
    t = E0 ∧ pureExec fn vargs m = some (v, m') := by
  cases h with
  | intro a r m hr => exact ⟨rfl, by simp [pureExec, hr]⟩

/-- No transition outside the domain of `fn`. -/
theorem pureSem_stuck {fn : I32 → Option I32} {ge : Senv} {a : I32} {m : Mem} {t : Trace}
    {v : Val} {m' : Mem} (hn : fn a = none) : ¬ PureSem fn ge [.Vint a] m t v m' := by
  intro h
  cases h with
  | intro _ r _ hr => rw [hn] at hr; cases hr

end LibcPure
end SafeCompCert
