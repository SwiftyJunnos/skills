# counter.c: ledger (sc)

## Approximations

| source | encoding | class |
|---|---|---|
| the global `int counter` | a shared `x` | exact |
| `worker`'s local `int t` | a per-thread `t` | exact |
| paired `pthread_create` and `pthread_join` calls | a single `worker ∥ worker` | exact |
| unlocked `int` accesses issued by two threads | sequentially consistent interleaved steps | over: C11 leaves this race without defined behaviour, whereas SC assigns each interleaving exactly one outcome |
| missing entry point | harness `main` storing the result in its local `r`, which the postcondition reads | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: true | `count_twice` itself zeroes `counter` |
| `post`: `r = 2` | comment: "return counter: 2" |

## Frozen

Frozen with `breeze-freeze Verify_sc.lean` ahead of the initial attempt:

frozen: 7a680d71276cd80d47c4c99a8e36f7b8819f7b1503a021975a387220bfe9a747

Clean rewrite of comments and formatting (`prog` and `spec` behaviour unchanged); re-frozen:

frozen: c8e84d97e7ff7739e7e41ab410e093462d8ab6a87c0208eeaecc3ebd997cab63

Port to the open-source `LHLConc` (`CProgram`, `CSpec`, `LHL.Conc.CHolds`): `counter` is now the global `x`, `t` and `r` are locals, and the harness's final `assert r == 2` became the postcondition `r = 2` (the same claim); re-frozen:

frozen: d725406a8bd412148502d78a1216ce57f370ef3d02ff23179df7d77678ee9ef4

The support library `LhlSkill` was dropped for its upstream copy in leanified-hoare-logic: `LhlSkill.Conc` became the upstream `LHLConc.Refute` (`mkCEntry` and `not_cholds_of_*` now in `LHL.Conc`), and the namespace moved from `LhlSkill.Examples.*` to `Breeze.Examples.*`. `prog` and `spec` remain unaltered; re-frozen:

frozen: 545e345c4bfcbf6c067f78bbd37ddc83c86e700607e501ef9cac534f2ad4d942
