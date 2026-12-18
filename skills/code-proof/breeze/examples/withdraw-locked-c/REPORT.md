# two_withdrawals (locked) — breeze lane: no bug found in the encoding

| semantics | outcome | evidence |
|---|---|---|
| sc | no bug found in the encoding | `Verify_sc.lean`, `two_withdrawals_ok` |

Under sequential consistency, the `two_withdrawals` encoding is fault-free and returns a non-negative balance for every scheduling of its two workers: exactly one withdrawal succeeds, and the result is `40`.

This is `withdraw-c` with the check and the subtraction in one critical section. `withdraw-c` has no data race either, but splits them across two critical sections, and is refuted with a `-20` overdraft.

## What was checked

- **Property**: with the mutex unlocked at entry, every interleaving finishes without a fault and with `two_withdrawals() >= 0`.
- **Not checked**: termination, together with weak-memory behaviours beyond SC (the mutex orders the accesses it protects).
- **Approximations**: none apart from the mutex model; consult `LEDGER_sc.md`.

## Native check

No replay is owed for a proof. As a sanity check, `withdraw-c/replay_sc.c` (the 50,000-call stress loop with a lock contender) linked against this `withdraw.c` on a 96-core Linux host ran all 50,000 calls without a negative balance in 5 of 5 runs each, plainly (about 3.5 s a run) and under ThreadSanitizer with clang 21 (48 to 64 s a run), which reported no data race.

## Evidence

`Verify_sc.lean` proves `two_withdrawals_ok` in rely-guarantee style (`LHLConc.RG`: a ghost recording which worker holds `m`, `Triple.par_bool` for the two workers, concluded by `Triple.cholds`); `breeze_check.py` reports `PASS two_withdrawals_ok (sc proof)`.

## Trust

| what | basis |
|---|---|
| the encoding | authored by the LLM; see `LEDGER_sc.md` |
