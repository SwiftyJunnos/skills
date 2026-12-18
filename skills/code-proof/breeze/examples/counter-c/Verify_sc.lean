/-
Worked example: `counter.c`, exhibiting a lost update between two
threads, refuted by one interleaving written out as an explicit `Reach`
derivation (one `Reach.step` per `CStep`).
-/
import LHLConc.Notation
import LHLConc.WfCheck
import LHLConc.Refute

namespace Breeze.Examples.Counter

open LHL LHL.Conc

/-! ## Encoding

The shared variable `counter` is the global `x`, and each worker's `t`
is a local (a `par` branch runs on its own copy of the locals).  Every
worker performs `t := x; x := t + 1`, two separate steps; the two
`pthread_create`/`pthread_join` pairs are combined into a single `∥`.
The harness stores the result of `count_twice` in the local `r` of
`main`, which the postcondition reads. -/

/-- `int t = counter; counter = t + 1;` -/
def worker : CCmd := CMD ("t" ::= G "x" ;; G "x" ::= V "t" + 1)

/-- `counter = 0; worker ∥ worker; r = counter;` -/
def main : CCmd := CMD (G "x" ::= 0) ;;; (worker ∥ worker) ;;; CMD ("r" ::= G "x")

def prog : CProgram := { ints := ["x"], arrays := [], procs := [], locals := ["t", "r"], main }

example : WfCProgram prog := by decide

/-! ## Specification

"return counter: 2", irrespective of the entry state (`counter` is
reset first). -/

def spec : CSpec := { pre := fun _ => True, post := fun _ σ => σ.lv "r" = 2 }

/-! ## Refutation

Each worker reads `x = 0` before either of them writes, hence both
write `1` and `count_twice` returns `1`.  Each `(v := …)` names the
value a step computes, so the final state is concrete and the
postcondition's failure is decided. -/

theorem count_twice_not_ok : ¬ CHolds spec prog :=
  not_cholds_of_post_mkCEntry (gv := fun _ => 0) (contents := fun _ => []) rfl trivial (by
    -- main: x := 0
    refine Reach.step .seq ?_
    refine Reach.step (.seqStep (.gassign_ok (v := 0) rfl)) ?_
    refine Reach.step .seqDone ?_
    -- main: fork
    refine Reach.step .seq ?_
    refine Reach.step (.seqStep .par) ?_
    -- left: t := x   reads x = 0
    refine Reach.step (.seqStep (.parLeft .seq)) ?_
    refine Reach.step (.seqStep (.parLeft (.seqStep (.lassign_ok (v := 0) rfl)))) ?_
    -- right: t := x   reads x = 0
    refine Reach.step (.seqStep (.parRight .seq)) ?_
    refine Reach.step (.seqStep (.parRight (.seqStep (.lassign_ok (v := 0) rfl)))) ?_
    -- left: x := t + 1   writes x = 1
    refine Reach.step (.seqStep (.parLeft .seqDone)) ?_
    refine Reach.step (.seqStep (.parLeft (.gassign_ok (v := 1) rfl))) ?_
    -- right: x := t + 1   writes x = 1 (the left write is lost)
    refine Reach.step (.seqStep (.parRight .seqDone)) ?_
    refine Reach.step (.seqStep (.parRight (.gassign_ok (v := 1) rfl))) ?_
    -- main: join
    refine Reach.step (.seqStep (.parDone rfl rfl)) ?_
    refine Reach.step .seqDone ?_
    -- main: r := x   reads x = 1; every thread has ended
    refine Reach.step (.lassign_ok (v := 1) rfl) ?_
    exact .done rfl)
    (by unfold spec; decide)

end Breeze.Examples.Counter
