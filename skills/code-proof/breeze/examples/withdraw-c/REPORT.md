# two_withdrawals — breeze lane: bug confirmed

| semantics | outcome | evidence |
|---|---|---|
| sc | bug confirmed | `Verify_sc.lean` / `two_withdrawals_not_ok`, with `replay_sc.c` reproducing the failure |

A return value of `-20` from `two_withdrawals()` is possible: both workers pass the check `balance >= 60` while `balance` is still `100`, each in its own critical section, and only then does each subtract `60`. The program has no data race; the bug is an atomicity violation, a check-then-act split across two critical sections.

## Witness

A 45-step explicit `Reach` derivation (one `Reach.step` per `CStep`, written out in `Verify_sc.lean`) supplies the witness:

1. worker 0: `lock(m)`; reads `balance = 100`, so `ok = 1`; `unlock(m)`;
2. worker 1: `lock(m)`; reads `balance = 100`, so `ok = 1`; `unlock(m)`;
3. worker 0: `lock(m)`; `balance = 40`; `unlock(m)`;
4. worker 1: `lock(m)`; `balance = -20`; `unlock(m)`;

and `two_withdrawals` returns `-20`.

## Native replay

ThreadSanitizer cannot see this bug: every access to `balance` while both workers are live holds `m`, so the accesses are ordered by happens-before and there is no data race to report. A single run of `two_withdrawals()` almost always takes the serial order (worker 0 creates first and runs both of its critical sections before worker 1 starts), which returns `40`. The replay has to make the bad schedule happen on the unchanged source.

`replay_sc.c` calls the unchanged `two_withdrawals()` in a loop of up to 50,000 calls and stops at the first negative result (exit 42). On its own, the window is the few instructions between a worker's `unlock` and its second `lock`, and on a 96-core Linux host the loop hit it about 3 to 4 times in 500,000 calls, too rarely to rely on. The driver therefore runs a contender thread that repeatedly takes `m`, spins for about a microsecond, and releases it. A worker that finds `m` held at its second `lock` sleeps, and the other worker's check gets in first. The contender never reads or writes `balance`; it only adds waiting, so every schedule it produces is one the program already has (another client of the same lock). With it, the overdraft showed within the first 15 calls.

Observed on that host, 5 runs each:

| build | result | first overdraft at call | ThreadSanitizer warnings |
|---|---|---|---|
| `cc -g -O0 -pthread` (gcc 11.5) | exit 42, `balance -20`, 5/5 | 3, 7, 13, 3, 15 | (not built in) |
| `breeze_replay.py`, gcc without a working TSan runtime: ran plainly | `REPRODUCED`, 5/5 | 2, 6, 1, 1, 7 | (not built in) |
| `breeze_replay.py`, `cc` = clang 21, `-fsanitize=thread` | `REPRODUCED`, 5/5 | 2, 7, 6, 4, 3 | 0 |

Each run took under 0.4 s including the build. Exit 42 under ThreadSanitizer comes from the replay's own overdraft check, not from `TSAN_OPTIONS=exitcode=42`: the output carries no ThreadSanitizer report. Contrast `counter-c`, where ThreadSanitizer flags the race on the first run and the wrong value is incidental.

## What was checked

- **Property**: under sequential consistency, every interleaving of the two workers should leave `balance >= 0` and return it.
- **Not checked**: termination was out of scope; the program has no data race, so weak-memory behaviours add nothing beyond SC here.
- **Approximations**: none apart from the mutex model; details sit in `LEDGER_sc.md`.

## Fix

Hold `m` across both the check and the subtraction, matching `withdraw-locked-c`: `lock(m); if (balance >= 60) balance -= 60; unlock(m);`. `withdraw-locked-c` proves that form for every interleaving.

## Evidence

The refutation rests on `Verify_sc.lean`'s theorem `two_withdrawals_not_ok`, reported by `breeze_check.py` as `PASS two_withdrawals_not_ok (sc refutation)`; the specification hash was locked in `LEDGER_sc.md` beforehand.

## Trust

| what | basis |
|---|---|
| the encoding | produced by the LLM; consult `LEDGER_sc.md` |
