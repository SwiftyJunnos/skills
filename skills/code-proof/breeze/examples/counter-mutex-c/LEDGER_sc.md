# counter.c (mutex): ledger (sc)

## Approximations

| source | encoding | class |
|---|---|---|
| the global `int counter` | a shared `x` | exact |
| `m` of type `pthread_mutex_t` together with its `lock`/`unlock` operations | global flag `m` driven by `LOCK "m"` / `UNLOCK "m"` (`⟨await m = 0 then m := 1⟩` / `m := 0`) | exact for a properly used non-recursive mutex |
| `worker`'s local `int t` | a per-thread local `t` | exact |
| paired `pthread_create` and `pthread_join` calls | a single `worker ∥ worker` | exact |
| missing entry point | harness `main` running both workers; the postcondition reads `counter` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `x = 0`, `m = 0` | "Called once, with counter at 0"; `m` starts out unlocked |
| `post`: `x = 2` | "return counter: 2" |

## Frozen

Frozen with `breeze-freeze Verify_sc.lean` ahead of the initial attempt:

frozen: 59777059af6651a93f3c7903c1703c8b48e0e33a8607e6ba4bba0a5214c81477

Clean rewrite of comments and formatting (`prog` and `spec` behaviour unchanged); re-frozen:

frozen: 6d2008f094da1be85fe13a0c2d318a76e127a84a778b9655d58aefaf55a68de0

Port to the open-source `LHLConc` (`CProgram`, `CSpec`, `LHL.Conc.CHolds`): `counter` and `m` are now globals, `t` a local, and the harness's final `assert counter == 2` was dropped, the postcondition `x = 2` stating the same claim; re-frozen:

frozen: 0db839f5b89470a59f6185177705047b6ac2642e9e9bd79e164687f7fd2e40ea

The support library `LhlSkill` was dropped for its upstream copy in leanified-hoare-logic (`LHLConc.Refute`); this proof imported none of it, and only the namespace moved, from `LhlSkill.Examples.*` to `Breeze.Examples.*`. `prog` and `spec` remain unaltered; re-frozen:

frozen: 2578b0168ab90c638a996d626234e5492faec11d1ffc74d9863fd1e5f25fd360
