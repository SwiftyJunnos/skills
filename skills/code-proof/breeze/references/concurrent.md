# Concurrent code: the concurrent semantics (`sc`)

After the semantics selection in `BREEZE.md`, apply this guide. Consult the nearest frozen example before writing Lean: `examples/counter-c` (a data race, refuted by an explicit interleaving) or `examples/counter-mutex-c` (its mutex fix, a rely-guarantee proof); `examples/withdraw-c` (a race-free check-then-act split across two critical sections, refuted) or `examples/withdraw-locked-c` (one critical section, proved with a lock-holder ghost). Treat the examples as proof patterns, not as new native evidence or current report templates.

## What the concurrent semantics models

The concurrent semantics (key `sc`) is the open-source `LHLConc` (namespace `LHL.Conc`): threads interleave over a single shared store under sequential consistency (SC, its memory model), one statement at a time, exposing interleaving faults without modelling weak memory. Locals are private to each thread. Neither termination nor deadlock freedom is established: an execution that stops with a thread still waiting (a deadlock, an `AWAIT` that never fires) or that diverges has no outcome and owes nothing.

Breeze has no weak-memory semantics. Relaxed, acquire, release or acquire-release atomics and non-SC fences can be encoded as ordinary accesses under the concurrent semantics, but only their SC executions are kept: classify them `under` in the ledger, and state in the report that weak-memory outcomes were not checked.

## The concurrent language: `CProgram`

```lean
import LHLConc.Notation   -- CMD, ;;;, ∥, CIF, CWHEN, CWHILE, ATOMIC, AWAIT, LOCK, UNLOCK
import LHLConc.WfCheck    -- WfCProgram, decided by checkCProgram
import LHLConc.Refute    -- refutations: mkCEntry, not_cholds_of_*
-- import LHLConc.RG      -- proofs: rely-guarantee (Triple, rg_* tactics, Triple.cholds)

namespace <Something>

open LHL LHL.Conc
-- open LHL.Conc.RG       -- only together with the LHLConc.RG import above
```

Under the concurrent semantics the checker accepts the sequential semantics' modules (`syntax.md`) and exactly these: `LHLConc.Syntax`, `LHLConc.Semantics`, `LHLConc.Notation`, `LHLConc.Wf`, `LHLConc.WfCheck`, `LHLConc.Lemmas`, `LHLConc.Refute`, `LHLConc.RG`, `LHLConc.RG.Assn`, `LHLConc.RG.Triple`, `LHLConc.RG.Rules`, `LHLConc.RG.Par`, `LHLConc.RG.Call`, `LHLConc.RG.Arrays`, `LHLConc.RG.Tactic`, `LHLConc.RG.Program`.

From `examples/counter-c/Verify_sc.lean`:

```lean
/-- `int t = counter; counter = t + 1;` -/
def worker : CCmd := CMD ("t" ::= G "x" ;; G "x" ::= V "t" + 1)

/-- `counter = 0; worker ∥ worker; r = counter;` -/
def main : CCmd := CMD (G "x" ::= 0) ;;; (worker ∥ worker) ;;; CMD ("r" ::= G "x")

def prog : CProgram := { ints := ["x"], arrays := [], procs := [], locals := ["t", "r"], main }

example : WfCProgram prog := by decide

def spec : CSpec := { pre := fun _ => True, post := fun _ σ => σ.lv "r" = 2 }
```

- `ints` and `arrays` are the shared state (read `G "x"`, `A "a" i`; written `G "x" ::= e`, `"a" ⟦i⟧ ::= e`). `locals` names the locals `main` and its threads use (read `V "t"`, written `"t" ::= e`); each `∥` branch starts with its own copy of its parent's locals, and after the join the parent continues with the left branch's. `procs` lists sequential procedures (`Proc`, as in `wp`) that threads may call, recursion included; each call runs statement by statement, interleaved with the other threads.
- `CMD c` embeds a sequential command (`Cmd.toC`): each basic command is one step, and its `;;`, `IF`, `WHILE` become the concurrent sequence, conditional and loop, so other threads can step between its statements. A `Cmd` also coerces to a `CCmd` where one is expected.
- `c₁ ;;; c₂` is the concurrent sequence, `c₁ ∥ c₂` forks two threads and joins once both have finished, `CIF b c₁ c₂`, `CWHEN b c`, `CWHILE b c` the concurrent control flow, `cblock [c₁, …]` a sequence from a list. Precedence: `;;` binds tighter than `∥`, which binds tighter than `;;;`.
- `ATOMIC c` runs the sequential `c` to its end as one step. `AWAIT b c` waits until `b` holds, then runs `c` in the same step as the test.
- `LOCK "m"` is `AWAIT (G "m" ==? 0) (G "m" ::= 1)`, `UNLOCK "m"` is `G "m" ::= 0`: declare `m` in `ints`, and require `σ.gv "m" = 0` in `pre` (`counter-mutex-c`).
- `CSpec` has `pre : State → Prop` on the entry state and `post : State → State → Prop` relating it to the final state once every thread has ended (`main`'s locals and the shared state). A concurrent program has no return value. `CHolds spec prog` quantifies over `CProgram.IsEntryState` exactly as `Holds` does over `IsEntryState`.

The classes below are applicable only where the ledger establishes the correspondence (`translation.md`). Record source location identity, sharing, and atomicity plus effects for every step.

| Source | Encoding | Correspondence to establish |
|---|---|---|
| Shared global or heap cell; shared buffer | Name in `ints`; buffer in `arrays` | Exact if the storage/alias model matches |
| Local of a thread function | Name in `locals`, read `V` | Exact if each thread observes its own copy |
| Two `pthread_create` … `pthread_join` threads | `t₁ ∥ t₂` | Exact for the represented fork/join lifecycle |
| `pthread_mutex_lock` / `unlock` | `LOCK "m"` / `UNLOCK "m"` | Exact for a correctly used non-recursive mutex |
| `SeqCst` atomic RMW (`fetch_add`, CAS) | `ATOMIC (…)` | Exact if the operation's effects match in the SC model |
| Relaxed / acquire / release atomics, non-SC fences | Plain SC accesses, or `ATOMIC (…)` for an RMW | Under: only the SC executions are kept |
| Racing plain accesses | Interleaved steps | Over for the SC interleaving abstraction; C11 makes the race undefined, while SC gives each interleaving a meaning. This does not model arbitrary C behaviour after UB. |
| Documented result | Store it where `post` reads it (a local of `main`, or a global), or end the harness with `ASSERT` | Justify the correspondence to the spec; an `ASSERT` turns a violation into a fault |

## Refute: one explicit interleaving

There is no interleaving search. A refutation is one complete execution, written out as an explicit `Reach` derivation: one `Reach.step` per `CStep`, ending in `.done rfl` (every thread has finished) or, for a fault, `Reach.fault` on the faulting step. Wrap it with `LHL.Conc.not_cholds_of_post_mkCEntry` (the execution ends in a state `post` rejects) or `LHL.Conc.not_cholds_of_fault_mkCEntry` (it faults). Both take the entry state's `gv` and `contents` as named arguments, then `P.toProgram.sizesArrayFree = true` (`rfl`), the precondition, and the `Reach` derivation; the post variant also takes `¬ spec.post σ₀ σ'`. Give each value-computing step its value, `(v := …)`, so the final state is concrete and the postcondition is decided.

The lost update of `examples/counter-c` (16 steps; both workers read `x = 0` before either writes):

```lean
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
```

The step vocabulary (`CStep`, `LHLConc/Semantics.lean`), read from the outside in: the term names where in the running program the step happens, the innermost constructor what it does.

| step | meaning |
|---|---|
| `.seq` | start a sequence `c₁ ;;; c₂` (or a `;;` inside `CMD`): run `c₁` first |
| `.seqStep s` | step `s` inside the first part of a running sequence |
| `.seqDone` | the first part has finished: go on with the second |
| `.par` | fork both threads |
| `.parLeft s`, `.parRight s` | step `s` of the left / right thread |
| `.parDone rfl rfl` | join, once both threads have finished |
| `.lassign_ok (v := …) rfl`, `.gassign_ok (v := …) rfl` | a local / global assignment, `rfl` checking the value |
| `.store_ok …`, `.havocL v`, `.havocG v`, `.assert_ok rfl`, `.assume_ok rfl` | the other basic commands; `.assert_false rfl`, `.store_oob …` fault |
| `.ite_true rfl`, `.ite_false rfl`, `.while_true rfl`, `.while_false rfl` | a test |
| `.atomic h`, `.await rfl h` | an atomic block, an `await` (`LOCK`), `h` a `BigStep` of its body |
| `.call …`, `.frameStep s`, `.frameDone`, `.frameRet` | enter a procedure, step inside it, return from it |

Write the comment for each group of steps (which thread, what it reads or writes) as in the example: it is the witness the report and the native replay must match. `Reach.of_steps` with `Steps` (`LHLConc.Lemmas`) runs a whole stretch of one thread at once. Procedure calls are entered and left explicitly (`.call`, `.frameStep`, `.frameDone`/`.frameRet`); inlining a short procedure keeps the derivation small.

Start from recognised patterns: a lost update between unlocked read-modify-write sequences, a check-then-act on shared state, a lock taken on one path but not another, an unprotected flag. Interleavings with two threads and a handful of steps are routine; deep or many-thread witnesses grow fast. When neither a refutation nor a proof closes within the 25-compile budget, report **no counterexample found (not a search)**: no interleaving was explored systematically.

## Prove: rely-guarantee or invariant

- **Rely-guarantee** (`LHLConc.RG`, `examples/counter-mutex-c`). `Triple F Γ Rl Gu P C Q R` is the triple: under procedure table `F` and contract table `Γ` (`RGTable.empty` with `Valid.empty` when nothing is called), with rely `Rl` and guarantee `Gu : Act Gh` (relations on ghost state and globals), from `P : GAssn Gh` the command `C` is safe, ends in `Q`, and returns in `R`. Define the ghost structure, the invariant, each thread's guarantee and its assertions as plain `def`s, and their stability under the other thread's guarantee as plain `theorem`s (`Stable (Gc (!b)) (At b k held)`): there are no registration attributes, so pass these lemmas explicitly. Derive each thread with `rg_seq [M₁, …, Mₖ]` (split a sequence at middle assertions), `rg_step`, `rg_if P₁ P₂`, `rg_while P₁`, or the rules directly (`Triple.await`, `Triple.lassign`, `Triple.gassign`, `Triple.atomic`, `Triple.seq`, `Triple.ite`, `Triple.whileDo`, `Triple.call`); close side conditions with `rg_simp`, `rg_stable`, `rg_eval`. Compose two threads with `Triple.par_bool` (one proof indexed by `b : Bool` covers `T false ∥ T true`) or `Triple.par`, and conclude with `Triple.cholds` (`count_twice_ok`), or `LHL.Conc.RG.programProvable_cholds` (import `LHLConc.RG.Program`). An atomic body's sequential premise can come from a `WpD` derivation through `AtomicPost.of_wp` (`LHLConc.RG.Program`).
- **Invariants** (`LHLConc.Lemmas`): state an invariant over runtime terms and states, prove it kept by every `CStep` and never faulting, and conclude `CSafe` with `CSafe.of_invariant`, unfolding `CHolds` by hand. Inversion lemmas (`CStep.*_inv`) help with the case analysis. This route is much heavier than rely-guarantee; it seldom fits the breeze budget beyond very small programs.

## Replay

Document the legal source input, the interleaving, the violated property, and the mapping from encoded steps to unchanged source. Observe the approval and verified isolation rules in `BREEZE.md`; employ scratch data and never a real deployment.

For C, provide `replay_sc.c` with a `main` that drives the real function and exits 42 when it exhibits the specific bug. `breeze_replay.py` compiles it using `-pthread` and ThreadSanitizer where the compiler and runtime support it. ThreadSanitizer exits 42 on a detected race; verify that its output identifies the race in the witness, not an unrelated race or harness failure. A clean exit without the detector cannot rule out that race. The two examples show the two replay patterns:

- **Data race** (`counter-c`): one call suffices, since ThreadSanitizer flags the racing accesses whatever the schedule; the wrong value is incidental.
- **Race-free atomicity violation** (`withdraw-c`): every shared access holds the lock, so ThreadSanitizer stays silent and only the bad schedule shows the bug. The replay calls the unchanged function in a bounded loop and exits 42 at the first violating result. When the window is a few instructions wide, widen it from the driver without touching the source: a contender thread that repeatedly takes the same lock and holds it briefly makes a thread block between its two critical sections (an extra client of the lock, adding waiting but no new step). Report the call count at which it showed, and confirm the ThreadSanitizer output is clean, so that exit 42 came from the replay's check.

Where the host or detector cannot exhibit the witness, report **bug suspected** and state what to run. A missed execution does not prove the witness spurious. In automatic bug-hunting mode, confirmation also requires reproduction in the unchanged original project's build and entry point. Report each semantics separately and use `report-template.md` for the roll-up.
