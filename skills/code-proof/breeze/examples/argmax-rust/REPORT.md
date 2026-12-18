# argmax — breeze lane: no bug found in the encoding

When `xs` is non-empty, `argmax(xs)` yields an index that is valid and points to an element no smaller than any other element; it does not panic.

The Lean proof concerns the while-language encoding inside `Verify.lean`, rather than the Rust source itself. Transfer to the source goes through `LEDGER.md`, where every entry is exact or over-approximating; that transfer rests on argument, not on a Lean theorem.

## What was checked

- **Property**: the outcome is an index into `xs`, and every element of `xs` is at most `xs[result]`. Tie-breaking is outside the property (the doc comment is silent; the implementation returns the earliest index).
- **Inputs**: all calls to `argmax(xs)` where `xs` is non-empty. Elements can be arbitrary integers, covering every `i32` slice.
- **Not checked**: termination (the loop iterates `len - 1` times; unproved); the empty slice, which the doc comment excludes (the implementation returns `0` there, not a valid index).
- **Native-run check** (`difftest/`, `run.sh`): 30 of 30 inputs matched the function produced by `rustc` with overflow and bounds checks enabled (including the empty slice, outside `pre`: both sides return `0`); none was skipped or failed to run. Observable fault classes: panics (overflow and bounds checks).
- **Approximations**: none; the translation is exact.

## Evidence

`Verify.lean`, theorem `argmax_ok`, proved by weakest precondition with a loop invariant; `breeze_check.py`: `PASS argmax_ok (wp proof)`; axioms: `propext`, `Classical.choice`, `Quot.sound`. The specification was frozen before the proof (frozen hash as recorded in `LEDGER.md`).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
