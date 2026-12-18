/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
Part of the release package of the verifier (LICENSE, NOTICE).
-/
import SafeCompCert.CsemDirect.EntryInv.Theorems
import SafeCompCert.CsemDirect.LocalStore.Witness
import SafeCompCert.CsemDirect.Exec.VecDemo

/-!
# Entry invariant: witness on `tests/e2e/vec.c`

For the program `p` of `tests/e2e/vec.c` (`LocalStore.Witness.p`, which passes
`LocalStore.checkProgram`: `LocalStore.Witness.check_p`, and has an initial state:
`LocalStore.Witness.initialState_exists`) and its function `sum(int *a, int n)`:

* `reachCallInv_sum`: the flat entry facts hold at every Csem-reachable call of `sum`, for every
  external specification with `ExtHides`; `reachCallInv_sum_libcMini`: for the libc fragment
  `libcMini` (whose `strlen` `vec.c` calls), so the hypotheses are jointly satisfied;
* `reachCallInv_sum_two`: a program-specific entry fact, derived from the arity invariant:
  every reachable call of `sum` has exactly two arguments;
* `reachCallInv_sum_and`: the two combined by `Transport.reachCallInv_and`, and
  `reachCallInv_sum_args`, the combination read as `args = [a, n]` with `a`, `n` pointing below
  `nextblock`;
* `flat_at_reached_sum` (non-vacuity, from review `csd-entryinv-review1`): a call of `sum`
  (identifier 47) *is* reachable under Csem with `libcMini` (`Exec.VecDemo.sum_pre_reached`, a
  checked concrete run from the initial state), and the flat facts hold there.
-/

namespace SafeCompCert
namespace CsemDirect
namespace EntryInv
namespace Witness

open CompCert
open LocalStore
open Transport (ReachCallInv reachCallInv_and)
open SafeCompCert.Testing.E2EVecSrc (fn_sum)
open LocalStore.Witness (p check_p)

theorem sum_params : fn_sum.fnParams.length = 2 := by decide +kernel

/-- **The flat entry facts at `sum`**, for every external specification with `ExtHides`. -/
theorem reachCallInv_sum {S : ExtSpec} (hS : ExtHides S) :
    ReachCallInv S p (.Internal fn_sum) (FlatFacts (globalenvC p)) :=
  reachCallInv_flat check_p hS _

theorem reachCallInv_sum_libcMini :
    ReachCallInv libcMini p (.Internal fn_sum) (FlatFacts (globalenvC p)) :=
  reachCallInv_sum libcMini_hides

/-- A program-specific entry fact: `sum` is always called with two arguments. -/
theorem reachCallInv_sum_two {S : ExtSpec} :
    ReachCallInv S p (.Internal fn_sum) (fun _ args => args.length = 2) := by
  intro s₀ t₀ k m args h₀ hr
  obtain ⟨tyargs, tres, cc, ht, hl⟩ := reachCallInv_arity (.Internal fn_sum) s₀ t₀ k m args h₀ hr
  simp only [typeOfFundef, typeOfFunction, CType.Tfunction.injEq] at ht
  rw [hl, ← ht.1, typeOfParams, List.length_map]
  exact sum_params

/-- **Combination** (`Transport.reachCallInv_and`). -/
theorem reachCallInv_sum_and {S : ExtSpec} (hS : ExtHides S) :
    ReachCallInv S p (.Internal fn_sum)
      (fun m args => FlatFacts (globalenvC p) m args ∧ args.length = 2) :=
  reachCallInv_and (reachCallInv_sum hS) reachCallInv_sum_two

/-- The combination, read off: the two arguments of `sum` point below `nextblock`. -/
theorem reachCallInv_sum_args {S : ExtSpec} (hS : ExtHides S) :
    ReachCallInv S p (.Internal fn_sum) (fun m args => Mem.Wf m ∧
      MemOk (fun _ => False) m ∧ ∃ a n, args = [a, n] ∧
        ValOk (fun _ => False) m.nextblock a ∧ ValOk (fun _ => False) m.nextblock n) := by
  intro s₀ t₀ k m args h₀ hr
  obtain ⟨⟨hwf, hok, hargs, _⟩, hlen⟩ := reachCallInv_sum_and hS s₀ t₀ k m args h₀ hr
  match args, hlen, hargs with
  | [a, n], _, hargs =>
      exact ⟨hwf, hok, a, n, rfl, hargs a (by simp), hargs n (by simp)⟩

/-! ## Non-vacuity: a reachable call of `sum` -/

theorem getOK_eq {A : Type} (r : Res A) (h1 h2) :
    LocalStore.Witness.getOK r h1 = Exec.VecDemo.getOK r h2 := by
  cases r with
  | OK a => rfl
  | Error e => simp [LocalStore.Witness.isOK] at h1

/-- The two extractions of `vec.c` (local store, executable demo) are the same program. -/
theorem p_eq : LocalStore.Witness.p = Exec.VecDemo.p := getOK_eq _ _ _

/-- **Non-vacuity of the flat entry facts on vec.c**: a Csem-reachable call of `sum` (id 47)
exists, and the flat facts hold there (under `libcMini`). -/
theorem flat_at_reached_sum :
    ∃ (b : Block) (fd : CFundefC) (s₀ : CState) (t₀ : Trace) (k : Cont) (m : Mem)
      (args : List Val),
      Genv.findSymbol (globalenvC LocalStore.Witness.p).genvGenv 47 = some b ∧
      Genv.findFunctPtr (globalenvC LocalStore.Witness.p).genvGenv b = some fd ∧
      InitialState LocalStore.Witness.p s₀ ∧
      Smallstep.Star (CompCert.Step LocalStore.libcMini (globalenvC LocalStore.Witness.p)) s₀ t₀
        (.Callstate fd args k m) ∧
      FlatFacts (globalenvC LocalStore.Witness.p) m args := by
  obtain ⟨b, fd, s₀, t₀, k, m, args, x, t, v, m', hb, hfd, h₀, hst, hpre, _⟩ :=
    Exec.VecDemo.sum_pre_reached LocalStore.libcMini
  rw [← p_eq] at hb hfd h₀ hst
  refine ⟨b, fd, s₀, t₀, k, m, args, hb, hfd, h₀, hst,
    reachCallInv_flat LocalStore.Witness.check_p LocalStore.libcMini_hides fd s₀ t₀ k m args h₀ hst⟩

end Witness
end EntryInv
end CsemDirect
end SafeCompCert
