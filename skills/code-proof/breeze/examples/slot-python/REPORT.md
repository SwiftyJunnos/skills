# slot — breeze lane: bug confirmed

For inputs whose post-`abs` hash ends in 8 or 9, `slot(name)` raises `IndexError`: the residue is computed modulo 10 while `TABLE` holds only 8 entries.

## Witness

The proof witnesses a hash with `abs(hash(name)) % 10 = 8`; the replay therefore hunts for a concrete name. Running `PYTHONHASHSEED=0 python3 replay.py` emits "slot('n2') raises IndexError: list index out of range". Roughly one name in five fails, independent of seed.

## What was checked

- **Property**: `slot` never raises and yields an entry of `TABLE`.
- **Inputs**: all invocations of `slot(name)`.
- **Not checked**: termination — trivial here.
- **Comparative native-run check**: skipped. The encoding havocs `hash(name)`; the `BREEZE.md` procedure would have passed a name's native hash into the `LHL.Interp.run` oracle and compared the results, which was not done. Only the native replay below ran (a replay, not a comparison against the encoding).
- **Approximations**: `hash(name)` was modelled as an arbitrary integer. The proof's value, `abs(hash(name)) % 10 = 8`, differs from the one the replay encountered: under `PYTHONHASHSEED=0` the first failing name, `'n2'`, yields `abs(hash('n2')) % 10 = 9`, the other index beyond the end of `TABLE`. The encoding faults on `9` just as on `8` (any index of 8 or more lies past the end), so the matching native value is `9` and the counterexample stands. The proof's own value also arises natively: `abs(hash('n29')) % 10 = 8` (Python 3.13, `PYTHONHASHSEED=0`).

## Fix

Use `TABLE[abs(hash(name)) % len(TABLE)]`. This run did not re-verify the change.

## Evidence

`Verify.lean` contains theorem `slot_not_ok`; `breeze_check.py` reports `PASS slot_not_ok (wp refutation)`; axioms are `propext` and `Quot.sound`. The specification was frozen ahead of the refutation (frozen hash as recorded in `LEDGER.md`). `breeze_replay.py` reports `REPRODUCED`.

## Trust

| what | basis |
|---|---|
| the encoding | authored by the LLM; see `LEDGER.md` |
