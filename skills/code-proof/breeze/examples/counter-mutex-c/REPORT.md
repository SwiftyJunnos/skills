# count_twice — breeze lane: no bug found in the encoding

| semantics | outcome | evidence |
|---|---|---|
| sc | no bug found in the encoding | `Verify_sc.lean`, `count_twice_ok` |

Under sequential consistency, the `count_twice` encoding is fault-free and returns `2` for every scheduling of its two workers.

## What was checked

- **Property**: starting from `counter = 0` with the mutex unlocked, every interleaving finishes without a fault and with `counter = 2`.
- **Not checked**: termination, together with weak-memory behaviours beyond SC (the mutex orders the accesses it protects).
- **Approximations**: none apart from the mutex model; consult `LEDGER_sc.md`.

## Evidence

`Verify_sc.lean` proves `count_twice_ok` in rely-guarantee style (`LHLConc.RG`: `Triple.par_bool`, concluded by `Triple.cholds`); `breeze_check.py` reports `PASS count_twice_ok (sc proof)`.

## Trust

| what | basis |
|---|---|
| the encoding | authored by the LLM; see `LEDGER_sc.md` |
