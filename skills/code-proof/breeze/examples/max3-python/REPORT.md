# max3 — breeze lane: no bug found in the encoding

For integers `a`, `b`, `c`, `max3(a, b, c)` yields one of its inputs, and no input exceeds it.

The verified claim covers the encoding in the while language inside `Verify.lean`, rather than the Python text. Transfer to the Python source rests on `LEDGER.md`, where every entry is exact or over-approximating; that transfer is reasoning, not a Lean theorem.

## What was checked

- **Property**: the returned value dominates `a`, `b` and `c`, and coincides with one of them.
- **Inputs**: all integer calls `max3(a, b, c)`.
- **Not checked**: termination (trivial here: no loop, no recursion).
- **Native-run check** (`difftest/`, `run.sh`): 97 of 97 inputs agreed with the Python function (boundary values up to `±2^64`, and 20 random inputs); none skipped or failed to run. Python can raise nothing here, so no fault class is observed.
- **Approximations**: none; the translation is exact.

## Evidence

`Verify.lean`, theorem `max3_ok`; `breeze_check.py`: `PASS max3_ok (wp proof)`; axioms: `propext`, `Classical.choice`, `Quot.sound`. Spec frozen before the proof (frozen hash as recorded in `LEDGER.md`).

## Trust

| what | basis |
|---|---|
| the encoding | written by the LLM; see `LEDGER.md` |
