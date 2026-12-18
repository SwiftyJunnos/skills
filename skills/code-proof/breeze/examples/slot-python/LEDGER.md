# slot.py: ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `hash(name)` | `HAVOC "h"`: any integer | over (Python yields a 64-bit value salted per process) |
| `name: str` | omitted: observed solely through `hash` | exact |
| `abs(…)` | `IF` | exact |
| `… % 10` | `%`: positive divisor, Euclidean = floor | exact |
| `TABLE[…]`, length 8 | global array populated by the harness; reads past the end raise `IndexError` | exact |
| no entry point | harness `main`: populates `TABLE`, executes global `r = slot(name)` | exact |

## Spec

| conjunct | source |
|---|---|
| no fault | implied: a lookup is expected not to raise |
| `post`: `r ∈ TABLE` | docstring: "the TABLE entry that name hashes to" |

## Frozen

Ran `breeze-freeze Verify.lean` ahead of the first attempt at `slot_not_ok`; the file was identical once work finished:

frozen: 6df2ec0e468157ac2d45d10ce263b150d33ef89752f690bc4816d20eb82f9c84

The checker now also digests the imports (from the head of the file through the close of the specification), since helpers placed before `## Encoding` can change the meaning of the spec. Content unchanged, region expanded:

frozen: 6fc04038683d89020707a72a0471baaa3ccc39687b4eb1680d5d917d2b14f8e5

LeanifiedHL turned `Wf` into a `Prop`, so the well-formedness `example` is now stated as `prog.Wf := Program.wf_of_wfKernel (by decide)`. Neither `prog` nor `spec` changed:

frozen: 8831b045caa4f8561c79e0c63cec049f93830253f8353253a9e02bcf503c0bfb

Adjusted for the breeze lane: comment wording in the encoding shifted ("LHL" became "the while language"); `prog` and `spec` stayed the same. Re-frozen:

frozen: 03f55d92cd29619001d84f160c8b7224f4628a1a1c3259139c74309e7f6565bc

Clean rewrite of comments and formatting (`prog` and `spec` behaviour unchanged); re-frozen:

frozen: 30e3153853be1ccc145cdbb46a64f3e86c1f8a886ffa3eeb77c7acf3f4fc0be8

Ported from LeanifiedHL to the open-source `LHL`: `slot` returns natively (`RETURN e`, no `ret_slot` global), `r` is a global scalar (`e.state.gv "r"`), `post` takes the `Exit` of `main`, the refutation runs the kernel-reducible reference interpreter (`LhlSkill.runMain`) with the havoc oracle `[8]` in place of `execWith`'s `pick`, and the well-formedness `example` is `checkProgram prog = true`. The claim is unchanged; re-frozen:

frozen: 7c3081c15ae1063629d78cb6a25a9a1c79c6966beb17f6671a78e86dda2210b5

The support library `LhlSkill` was dropped for its upstream copy in leanified-hoare-logic: `LhlSkill.Entry` became the upstream `LHL.Interp.Entry` (`mkEntry`, `vals`, `arrs`, `runMain` and `not_holds_of_runMain*` now in `LHL.Interp`), and the namespace moved from `LhlSkill.Examples.*` to `Breeze.Examples.*`. `prog` and `spec` remain unaltered; re-frozen:

frozen: a8c1810b645543b3f07b44d0a3b20615871e308948049412461e9a703751287e
