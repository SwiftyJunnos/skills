# withdraw.c: ledger (sc)

## Approximations

| source | encoding | class |
|---|---|---|
| the global `int balance` | a shared `x` | exact |
| `m` of type `pthread_mutex_t` together with its `lock`/`unlock` operations | global flag `m` driven by `LOCK "m"` / `UNLOCK "m"` (`⟨await m = 0 then m := 1⟩` / `m := 0`) | exact for a properly used non-recursive mutex |
| `worker`'s local `int ok = (balance >= 60)` | a per-thread local `ok`, set by `IF (G "x" >=? 60) ("ok" ::= 1) ("ok" ::= 0)` | exact: the test and the write run inside the first critical section, and `ok` is private |
| `if (ok) { … }` | `CWHEN (V "ok" ==? 1) (…)` | exact: `ok` is `0` or `1` |
| `balance -= 60` | `G "x" ::= G "x" - 60`, one step inside the second critical section | exact: the read and the write both hold `m` |
| `balance = 100` and `return balance` in `two_withdrawals` | `G "x" ::= 100` before the fork, `"r" ::= G "x"` after the join | exact: both run on the calling thread while no worker is live |
| paired `pthread_create` and `pthread_join` calls | a single `worker ∥ worker` | exact |
| missing entry point | harness `main` storing the result in its local `r`, which the postcondition reads | exact |

No data race: every access to `balance` while both workers are live holds `m`, so C11 gives every execution a defined meaning and SC interleaving of the critical sections is exact.

## Spec

| conjunct | source |
|---|---|
| `pre`: `m = 0` | `PTHREAD_MUTEX_INITIALIZER`; `two_withdrawals` sets `balance` itself |
| `post`: `r ≥ 0` | comment: "return the balance: never negative (no overdraft)" |

## Frozen

Frozen with `breeze-freeze Verify_sc.lean` ahead of the initial attempt:

frozen: 0f7f427f33b0e256a90482c2d1657b1f8b735c0f1a85da1b890ddecc90412b46

The support library `LhlSkill` was dropped for its upstream copy in leanified-hoare-logic: `LhlSkill.Conc` became the upstream `LHLConc.Refute` (`mkCEntry` and `not_cholds_of_*` now in `LHL.Conc`), and the namespace moved from `LhlSkill.Examples.*` to `Breeze.Examples.*`. `prog` and `spec` remain unaltered; re-frozen:

frozen: 556e8d39908a1ed0c7b353329d2b0bab87d1021d19630315c37f6dc9a6eda3d7
