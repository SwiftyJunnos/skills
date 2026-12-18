# sum.c: ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `const int* a`, holding `n` elements | global `a` array sized `len`; harness supplies `len` as `n` | exact |
| `s += a[i]` (`int`) | unbounded `+`, guarded by `ASSERT` confirming the `int` range | exact: overflow is UB, represented as a fault |
| `a[i]` with `i = n` | out-of-range reads raise a fault | exact in the while language; C does not reliably crash (UB): verify via valgrind replay |
| no entry point | harness `main` runs `r = sum(a, len)` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `0 ≤ len`, elements are `int`s | `n` is a length and `a` an `int` array, per "the n elements of a" |
| `post`: `r = sum of a` | comment: "the sum of the n elements of a" |

## Frozen

Run `breeze-freeze Verify.lean` prior to the initial attempt on `sum_not_ok`; still identical on completion:

frozen: 040b84a0aa512af48738b6284023fc73986368e7571ce8d43969b65024def97f

The checker currently also hashes the imports (from the top of the file through the end of the specification), since definitions placed above `## Encoding` could alter the specification's meaning. Text identical, region expanded:

frozen: c96aa4fdd8b92aff7347fb6d5c920cadd3e7b45322fd2e5e28dcf2411649a222

LeanifiedHL reclassified `Wf` as a `Prop`, so the well-formedness `example` now appears as `prog.Wf := Program.wf_of_wfKernel (by decide)`. Both `prog` and `spec` remain unaltered:

frozen: 0f8b665549c49d1c285439755c6c4e52542e0cbed40c603b85e169abfae272fc

Clean rewrite of comments and formatting (`prog` and `spec` behaviour unchanged); re-frozen:

frozen: 65bb3bb99cbf10a11c0251080801cf86802016282eac603074556bf77380556a

Ported from LeanifiedHL to the open-source `LHL`: `sum` returns natively (`RETURN e`, no `ret_sum` global), `len` and `r` are global scalars (`G "len"`, `e.state.gv "r"`), `post` takes the `Exit` of `main`, the refutation runs the kernel-reducible reference interpreter (`LhlSkill.runMain`), and the well-formedness `example` is `checkProgram prog = true`. The claim is unchanged; re-frozen:

frozen: 8b5264113b85fa6b9e9ecf3038bba4bbf4a90e4e27f4b3009dc238803c75921b

The support library `LhlSkill` was dropped for its upstream copy in leanified-hoare-logic: `LhlSkill.Entry` became the upstream `LHL.Interp.Entry` (`mkEntry`, `vals`, `arrs`, `runMain` and `not_holds_of_runMain*` now in `LHL.Interp`), and the namespace moved from `LhlSkill.Examples.*` to `Breeze.Examples.*`. `prog` and `spec` remain unaltered; re-frozen:

frozen: dd6063d9cf13990a6813b51a4b6196a766cad473e820714d4a1ef3691fb73755
