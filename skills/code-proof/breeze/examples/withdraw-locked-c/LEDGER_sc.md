# withdraw.c (locked): ledger (sc)

## Approximations

| source | encoding | class |
|---|---|---|
| the global `int balance` | a shared `x` | exact |
| `m` of type `pthread_mutex_t` together with its `lock`/`unlock` operations | global flag `m` driven by `LOCK "m"` / `UNLOCK "m"` (`⟨await m = 0 then m := 1⟩` / `m := 0`) | exact for a properly used non-recursive mutex |
| `if (balance >= 60) balance -= 60;` | `WHEN (G "x" >=? 60) (G "x" ::= G "x" - 60)`, a test step and an assignment step, both inside the critical section | exact: every read and write holds `m` |
| `balance = 100` and `return balance` in `two_withdrawals` | `G "x" ::= 100` before the fork, `"r" ::= G "x"` after the join | exact: both run on the calling thread while no worker is live |
| paired `pthread_create` and `pthread_join` calls | a single `worker ∥ worker` | exact |
| missing entry point | harness `main` storing the result in its local `r`, which the postcondition reads | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `m = 0` | `PTHREAD_MUTEX_INITIALIZER`; `two_withdrawals` sets `balance` itself |
| `post`: `r ≥ 0` | comment: "return the balance: never negative (no overdraft)" |

## Frozen

Frozen with `breeze-freeze Verify_sc.lean` ahead of the initial attempt:

frozen: 344e625f5d0cadcc15430c323efecbb2dc4ea4363505a89ad38990094add55a0

The support library `LhlSkill` was dropped for its upstream copy in leanified-hoare-logic (`LHLConc.Refute`); this proof imported none of it, and only the namespace moved, from `LhlSkill.Examples.*` to `Breeze.Examples.*`. `prog` and `spec` remain unaltered; re-frozen:

frozen: 99bf55a9bbe73eb423c8266aa3de0135e9e5e6b8052fe1f9382bb6796dd51c40
