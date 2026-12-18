/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.LocalStore.Initial
import SafeCompCert.CsemDirect.LocalStore.LibcHides
import SafeCompCert.CsemDirect.LocalStore.Call
import SafeCompCert.Testing.E2EVecSrc

/-!
# Local store: satisfiability witness on `tests/e2e/vec.c`

The program `p` of `tests/e2e/vec.c` (the extracted Csyntax term `Testing.E2EVecSrc`, assembled
here with `makeProgram`, as the generator does):

* passes the program check (`check_p`) and has an initial state (`initialState_exists`);
* its promotable locals are computed: all the scalar parameters and locals of `sum`
  (`promotable_sum`: `a`, `n`, `i`, `s`), but not the local `m` of `vec_max`, whose address is
  passed to `store_max` (`not_promotable_vec_max`);
* the invariant holds at its initial state (`inv_initial_p`), hence at every Cstrategy-reachable
  state, for every external specification with `ExtHides`
  (`inv_reachable_p`), e.g. `noExt` (`inv_reachable_p_noExt`) and the libc fragment `libcMini`
  (`strlen`, which `vec.c` calls, `memcpy`, `memset`, `putchar`: `inv_reachable_p_libcMini`).

* entering `sum` (from any call state satisfying `Inv`, e.g. one reached from `main` through
  `vec_sum`) yields a state satisfying `Inv` in which the blocks of `a`, `n`, `i`, `s` are
  protected (`sum_entry_protected`): the protected set is not empty.  This is a generic step, not
  a concrete run from `main`, which would need the initial memory computed.

The three hypotheses of the local-store theorems (`ExtHides S`, `GenvOk ge`, `Inv ge s`) are
thereby jointly satisfied.
-/

namespace SafeCompCert
namespace CsemDirect
namespace LocalStore
namespace Witness

open CompCert
open SafeCompCert.Testing.E2EVecSrc (types defs pub mainId fn_sum fn_vec_max fn_main)

set_option maxRecDepth 100000

/-- The pass succeeded. -/
def isOK {A : Type} : Res A → Bool
  | .OK _ => true
  | .Error _ => false

/-- The result of a computation known to succeed. -/
def getOK {A : Type} : (r : Res A) → isOK r = true → A
  | .OK a, _ => a
  | .Error _, h => nomatch h

theorem mk_ok : isOK (makeProgram types defs pub mainId) = true := by decide +kernel

/-- The CompCert C program of `tests/e2e/vec.c`. -/
def p : CsyntaxProgram := getOK _ mk_ok

theorem check_p : checkProgram p = true := by decide +kernel

theorem checkInitialState_p : VerifierWF.checkInitialState p = [] := by decide +kernel

theorem initialState_exists : ∃ s, InitialState p s := by
  obtain ⟨b, f, m₀, hm, hs, hf, ht⟩ := VerifierWF.hasInitialStateSource_of_check checkInitialState_p
  exact ⟨_, .initial_state_intro b (.Internal f) m₀ hm hs hf ht⟩

/-- `a`, `n`, `i`, `s` (identifiers 43, 44, 45, 46) are the promotable locals of `sum`. -/
theorem promotable_sum : promotableLocals fn_sum = [43, 44, 45, 46] := by decide +kernel

/-- The local `m` (identifier 58) of `vec_max` is address-taken: not promotable. -/
theorem not_promotable_vec_max : isPromotable fn_vec_max 58 = false := by decide +kernel

/-- The five scalar locals of `main` are promotable. -/
theorem promotable_main : promotableLocals fn_main = [46, 58, 45, 62, 63] := by decide +kernel

theorem genvOk_p : GenvOk (globalenvC p) := genvOk_of_check check_p

/-- The invariant is established at the initial state. -/
theorem inv_initial_p : ∃ s, InitialState p s ∧ Inv (globalenvC p) s := by
  obtain ⟨s, hs⟩ := initialState_exists
  exact ⟨s, hs, inv_initial check_p hs⟩

/-- The invariant holds at every Cstrategy-reachable state. -/
theorem inv_reachable_p {S : ExtSpec} (hS : ExtHides S) {s₀ s : CState} {t : Trace}
    (h₀ : InitialState p s₀) (hst : Smallstep.Star (Cstrategy.Step S (globalenvC p)) s₀ t s) :
    Inv (globalenvC p) s :=
  inv_reachable hS check_p h₀ hst

theorem inv_reachable_p_noExt {s₀ s : CState} {t : Trace} (h₀ : InitialState p s₀)
    (hst : Smallstep.Star (Cstrategy.Step noExt (globalenvC p)) s₀ t s) :
    Inv (globalenvC p) s :=
  inv_reachable_p noExt_hides h₀ hst

theorem inv_reachable_p_libcMini {s₀ s : CState} {t : Trace} (h₀ : InitialState p s₀)
    (hst : Smallstep.Star (Cstrategy.Step libcMini (globalenvC p)) s₀ t s) :
    Inv (globalenvC p) s :=
  inv_reachable_p libcMini_hides h₀ hst

/-- Entering `sum`: the invariant holds and its four promotable locals are protected. -/
theorem sum_entry_protected {S : ExtSpec} (hS : ExtHides S) {vargs : List Val} {k : Cont}
    {m : Mem} {t : Trace} {s : CState}
    (hinv : Inv (globalenvC p) (.Callstate (.Internal fn_sum) vargs k m))
    (hst : Cstrategy.Step S (globalenvC p) (.Callstate (.Internal fn_sum) vargs k m) t s) :
    Inv (globalenvC p) s ∧ ∃ e m', s = .State fn_sum fn_sum.fnBody k e m' ∧
      ∀ x ∈ promotableLocals fn_sum, ∃ b ty, e.get x = some (b, ty) ∧ protE fn_sum e b := by
  refine ⟨(step_ok hS genvOk_p hst hinv).1, ?_⟩
  obtain ⟨e, m', rfl, h⟩ := entry_protected hst
  refine ⟨e, m', rfl, fun x hx => h x ?_ ?_⟩
  · rw [promotable_sum] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel
  · rw [promotable_sum] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide

end Witness
end LocalStore
end CsemDirect
end SafeCompCert
