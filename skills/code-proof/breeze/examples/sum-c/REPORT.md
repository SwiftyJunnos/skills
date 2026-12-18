# sum — breeze lane: bug confirmed

In `sum(a, n)`, the loop accesses one position beyond the end of `a`: it iterates over `i = 0 … n` rather than stopping at `n-1`.

## Witness

Passing `a = {1, 2, 3}` to `sum(a, 3)` (where `a` comes from a 3-element `malloc`'d array) causes an access to `a[3]`. Replaying under `gcc -g sum.c replay.c -o replay && valgrind ./replay` yields "Invalid read of size 4 … 0 bytes after a block of size 12". Running the binary natively, without valgrind, produced `6` and terminated normally: ordinary testing does not expose this defect.

## What was checked

- **Property**: accesses remain in bounds, integer overflow does not occur, and the return value equals the total of the `n` elements.
- **Inputs**: all invocations of `sum(a, n)` where `n ≥ 0` and `a` contains `n` ints.
- **Not checked**: termination.
- **Native-run check** (`difftest/`, `run.sh`): all 31 of 31 inputs matched, each one faulting in the encoding and in the C function, compiled with `-O0 -ftrapv`, ASan and UBSan; no input was skipped or failed to run. Observable fault classes: heap overflow (ASan), signed overflow (UBSan, `-ftrapv`). Not observable: reads of uninitialised memory.
- **Approximations**: none; the translation is exact.

## Fix

Use `for (int i = 0; i < n; i++)`. This run did not re-check the fix.

## Evidence

`Verify.lean`, theorem `sum_not_ok`; `breeze_check.py`: `PASS sum_not_ok (wp refutation)`; axioms: `propext`, `Quot.sound`. The specification was frozen ahead of the refutation (frozen hash as recorded in `LEDGER.md`).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
