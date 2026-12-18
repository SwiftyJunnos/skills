/-
Worked example: `withdraw.c`, a check-then-act split across two critical
sections. Every access to the shared balance holds the mutex, so there is
no data race, yet two withdrawals can both pass the check: an atomicity
violation, refuted by one interleaving written out as an explicit `Reach`
derivation (one `Reach.step` per `CStep`).
-/
import LHLConc.Notation
import LHLConc.WfCheck
import LHLConc.Refute

namespace Breeze.Examples.Withdraw

open LHL LHL.Conc

/-! ## Encoding

The shared variable `balance` is the global `x`, the mutex `m` a global
flag (`LOCK "m"` waits for `m = 0` and sets it to `1` in one step,
`UNLOCK "m"` resets it), and each worker's `ok` is a local (a `par`
branch runs on its own copy of the locals).  `int ok = (balance >= 60)`
is a test of `x` followed by a write of `1` or `0` to `ok`, both inside
the first critical section.  The two `pthread_create`/`pthread_join`
pairs are combined into a single `∥`.  The harness stores the result of
`two_withdrawals` in the local `r` of `main`, which the postcondition
reads. -/

/-- `lock(m); int ok = (balance >= 60); unlock(m);
    if (ok) { lock(m); balance -= 60; unlock(m); }` -/
def worker : CCmd :=
  LOCK "m" ;;; CMD (IF (G "x" >=? 60) ("ok" ::= 1) ("ok" ::= 0)) ;;; UNLOCK "m" ;;;
    CWHEN (V "ok" ==? 1) (LOCK "m" ;;; CMD (G "x" ::= G "x" - 60) ;;; UNLOCK "m")

/-- `balance = 100; worker ∥ worker; r = balance;` -/
def main : CCmd := CMD (G "x" ::= 100) ;;; (worker ∥ worker) ;;; CMD ("r" ::= G "x")

def prog : CProgram :=
  { ints := ["x", "m"], arrays := [], procs := [], locals := ["ok", "r"], main }

example : WfCProgram prog := by decide

/-! ## Specification

The mutex begins unlocked (`PTHREAD_MUTEX_INITIALIZER`: `m = 0`);
"return the balance: never negative (no overdraft)": `r ≥ 0`.
`two_withdrawals` sets the balance itself, so nothing else is assumed. -/

def spec : CSpec := { pre := fun σ => σ.gv "m" = 0, post := fun _ σ => σ.lv "r" ≥ 0 }

/-! ## Refutation

Both workers pass the check while `x = 100`, each in its own critical
section, before either subtracts; then each subtracts `60` under the
lock, and `two_withdrawals` returns `-20`.  Each `(v := …)` names the
value a step computes, so the final state is concrete and the
postcondition's failure is decided. -/

theorem two_withdrawals_not_ok : ¬ CHolds spec prog :=
  not_cholds_of_post_mkCEntry (gv := fun _ => 0) (contents := fun _ => []) rfl rfl (by
    -- main: x := 100
    refine Reach.step .seq ?_
    refine Reach.step (.seqStep (.gassign_ok (v := 100) rfl)) ?_
    refine Reach.step .seqDone ?_
    -- main: fork
    refine Reach.step .seq ?_
    refine Reach.step (.seqStep .par) ?_
    -- left: lock(m)
    refine Reach.step (.seqStep (.parLeft .seq)) ?_
    refine Reach.step (.seqStep (.parLeft (.seqStep (.await rfl (.gassign_ok (v := 1) rfl))))) ?_
    refine Reach.step (.seqStep (.parLeft .seqDone)) ?_
    -- left: ok = (x >= 60)   reads x = 100, so ok = 1
    refine Reach.step (.seqStep (.parLeft .seq)) ?_
    refine Reach.step (.seqStep (.parLeft (.seqStep (.ite_true rfl)))) ?_
    refine Reach.step (.seqStep (.parLeft (.seqStep (.lassign_ok (v := 1) rfl)))) ?_
    refine Reach.step (.seqStep (.parLeft .seqDone)) ?_
    -- left: unlock(m)
    refine Reach.step (.seqStep (.parLeft .seq)) ?_
    refine Reach.step (.seqStep (.parLeft (.seqStep (.gassign_ok (v := 0) rfl)))) ?_
    refine Reach.step (.seqStep (.parLeft .seqDone)) ?_
    -- right: lock(m)
    refine Reach.step (.seqStep (.parRight .seq)) ?_
    refine Reach.step (.seqStep (.parRight (.seqStep (.await rfl (.gassign_ok (v := 1) rfl))))) ?_
    refine Reach.step (.seqStep (.parRight .seqDone)) ?_
    -- right: ok = (x >= 60)   reads x = 100 still, so ok = 1
    refine Reach.step (.seqStep (.parRight .seq)) ?_
    refine Reach.step (.seqStep (.parRight (.seqStep (.ite_true rfl)))) ?_
    refine Reach.step (.seqStep (.parRight (.seqStep (.lassign_ok (v := 1) rfl)))) ?_
    refine Reach.step (.seqStep (.parRight .seqDone)) ?_
    -- right: unlock(m)
    refine Reach.step (.seqStep (.parRight .seq)) ?_
    refine Reach.step (.seqStep (.parRight (.seqStep (.gassign_ok (v := 0) rfl)))) ?_
    refine Reach.step (.seqStep (.parRight .seqDone)) ?_
    -- left: if (ok) taken; lock(m)
    refine Reach.step (.seqStep (.parLeft (.ite_true rfl))) ?_
    refine Reach.step (.seqStep (.parLeft .seq)) ?_
    refine Reach.step (.seqStep (.parLeft (.seqStep (.await rfl (.gassign_ok (v := 1) rfl))))) ?_
    refine Reach.step (.seqStep (.parLeft .seqDone)) ?_
    -- left: x -= 60   writes x = 40
    refine Reach.step (.seqStep (.parLeft .seq)) ?_
    refine Reach.step (.seqStep (.parLeft (.seqStep (.gassign_ok (v := 40) rfl)))) ?_
    refine Reach.step (.seqStep (.parLeft .seqDone)) ?_
    -- left: unlock(m); the left thread has ended
    refine Reach.step (.seqStep (.parLeft (.gassign_ok (v := 0) rfl))) ?_
    -- right: if (ok) taken; lock(m)
    refine Reach.step (.seqStep (.parRight (.ite_true rfl))) ?_
    refine Reach.step (.seqStep (.parRight .seq)) ?_
    refine Reach.step (.seqStep (.parRight (.seqStep (.await rfl (.gassign_ok (v := 1) rfl))))) ?_
    refine Reach.step (.seqStep (.parRight .seqDone)) ?_
    -- right: x -= 60   writes x = -20 (the overdraft)
    refine Reach.step (.seqStep (.parRight .seq)) ?_
    refine Reach.step (.seqStep (.parRight (.seqStep (.gassign_ok (v := -20) rfl)))) ?_
    refine Reach.step (.seqStep (.parRight .seqDone)) ?_
    -- right: unlock(m); the right thread has ended
    refine Reach.step (.seqStep (.parRight (.gassign_ok (v := 0) rfl))) ?_
    -- main: join
    refine Reach.step (.seqStep (.parDone rfl rfl)) ?_
    refine Reach.step .seqDone ?_
    -- main: r := x   reads x = -20; every thread has ended
    refine Reach.step (.lassign_ok (v := -20) rfl) ?_
    exact .done rfl)
    (by unfold spec; decide)

end Breeze.Examples.Withdraw
