# count_twice — breeze lane: bug confirmed

| semantics | outcome | evidence |
|---|---|---|
| sc | bug confirmed | `Verify_sc.lean` / `count_twice_not_ok`, with `replay_sc.c` reproducing the failure |

A return value of `1` from `count_twice()` is possible: each worker samples `counter = 0` prior to any write, collapsing two increments into one.

## Witness

A 16-step explicit `Reach` derivation (one `Reach.step` per `CStep`, written out in `Verify_sc.lean`) supplies the witness: worker 0 observes `0` and worker 1 observes `0`, followed by writes of `1` from both workers, yielding `1` from `count_twice`. Running that scenario through `breeze_replay.py` under `cc -pthread -fsanitize=thread` makes ThreadSanitizer flag a data race on `counter` between the pair of workers.

## What was checked

- **Property**: under sequential consistency, every interleaving of the two workers should yield `2` from `count_twice()`.
- **Not checked**: termination was out of scope; behaviours under weak memory beyond SC were excluded (C11 already treats the race as undefined behaviour).
- **Approximations**: a sole over-approximation was in play (SC standing in for a C11 data race); details sit in `LEDGER_sc.md`.

## Fix

Guard `t = counter; counter = t + 1` with a mutex, matching `counter-mutex-c`, or replace it with an atomic `fetch_add`. This run did not re-examine the amended program.

## Evidence

The refutation rests on `Verify_sc.lean`'s theorem `count_twice_not_ok`, reported by `breeze_check.py` as `PASS count_twice_not_ok (sc refutation)`; the specification hash was locked in `LEDGER_sc.md` beforehand.

## Trust

| what | basis |
|---|---|
| the encoding | produced by the LLM; consult `LEDGER_sc.md` |
