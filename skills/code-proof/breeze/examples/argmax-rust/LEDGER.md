# argmax.rs: ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `xs: &[i32]` | global array `xs`, length the input `len`, passed as `n` | exact |
| `xs[i]`, `xs[best]` | array reads; out of range faults as Rust panics | exact |
| `for i in 1..xs.len()` | `WHILE (V "i" <? V "n")` | exact |
| `i32` elements | unbounded `Int`: only compared, never computed on | exact |
| `usize` `best`, `i`, `i + 1` | unbounded: stays in `[0, n]`, so no overflow | exact |
| no entry point | harness `main`: global `r = argmax(xs)` (native `RETURN`) | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `1 ≤ len` | doc: "which must not be empty" |
| `0 ≤ r ∧ r < len` | doc: "index" |
| `∀ k < len, xs[k] ≤ xs[r]` | doc: "of the largest element" |
| ties: unconstrained | the doc does not say which index; the code returns the first |
| checks: `argmax(&[3, 9, 2]) == 1`, `argmax(&[7]) == 0` | the `#[test]` |

## Frozen

Run `breeze-freeze Verify.lean` ahead of the inaugural `argmax_ok` attempt, and leave it untouched through completion:

frozen: d1f896042b53782fd0a7a65e7cdbd32e4ae8fe01bea48492d63e47613686c480

The checker now also covers the imports, i.e. the span beginning at the top of the file and ending with the specification, since helpers placed before `## Encoding` can alter how the specification is interpreted. Identical text, expanded region:

frozen: e50c663f948dc62a588e84882960aecebea7881221758e13eb821dbdb62d06e8

LeanifiedHL promoted `Wf` to a `Prop`, so the well-formedness `example` now reads `prog.Wf := Program.wf_of_wfKernel (by decide)`. `prog` and `spec` are unchanged:

frozen: 2b96ba3b73750b680929c90ebd0de644110967ea5d6ff730cf9eac111ef36f2a

Renamed for the breeze lane: only the wording of the encoding's comments changed ("LHL" became "the while language"); `prog` and `spec` remain unaltered. Re-frozen:

frozen: edfaad655a31aacfd49c5dbde15c890d1c00dea91c4fbede82e82722fe9fec04

Clean rewrite of comments and formatting (`prog` and `spec` behaviour unchanged); re-frozen:

frozen: b56f1823edfd0c2cb694929bc2d4523747066dd2396a0e2484ffb1e60a0901ff

Ported from LeanifiedHL to the open-source `LHL`: `argmax` returns natively (`RETURN e`, no `ret_argmax` global), `len` and `r` are global scalars (`G "len"`, `e.state.gv "r"`), `post` takes the `Exit` of `main`, and the well-formedness `example` is `checkProgram prog = true`. The claim is unchanged; re-frozen:

frozen: 0cf1acf5f4654d1758300f0410d79ae10365e55c5f12694dab9d5981178e44cd

The support library `LhlSkill` was dropped for its upstream copy in leanified-hoare-logic: `LhlSkill.Entry` became the upstream `LHL.Interp.Entry` (`mkEntry`, `vals`, `arrs`, `runMain` and `not_holds_of_runMain*` now in `LHL.Interp`), and the namespace moved from `LhlSkill.Examples.*` to `Breeze.Examples.*`. `prog` and `spec` remain unaltered; re-frozen:

frozen: 8944f5c1429f46eacb877d315da9185a99b433b263b57112553fbe4a74df0f58
