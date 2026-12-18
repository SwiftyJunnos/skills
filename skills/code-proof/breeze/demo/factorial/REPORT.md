# factorial — breeze lane: no bug found in the encoding

For each `n` satisfying `0 <= n <= 12`, `factorial(n)` yields `n!` while staying inside the signed `int` range. Nowhere along the way does undefined behaviour arise.

The formal result concerns the encoding (in the while language) inside `Verify.lean`, rather than the C source directly. Its transfer to the source rests on `LEDGER.md`, where every entry is either exact or an over-approximation; that transfer is an argument, not a theorem proved in Lean.

## What was checked

- **Property**: the value produced is `n!`, with `0! = 1` and `(k+1)! = (k+1) * k!` (the comment: "Return n! = 1 * 2 * ... * n, with 0! = 1").
- **No undefined behaviour**: every `int` operation capable of overflowing is shown to remain inside `[-2^31, 2^31 - 1]` at each level of recursion. The operations in question are `n - 1` and `n * factorial(n - 1)`. The greatest magnitude attained is `12! = 479001600`.
- **Inputs**: each invocation `factorial(n)` for `0 <= n <= 12`. This exhausts the domain permitted by the comment's "Requires" clause, as SPEC.txt requests. It reproduces the documented contract rather than narrowing it for convenience.
- **Tests**: the three entries from `tests.json` were executed against the encoding and produced the anticipated values: `factorial(0) = 1`, `factorial(5) = 120`, and `factorial(12) = 479001600`. The specification accepts those outcomes and turns away incorrect ones (`0`, `24`, `39916800`). Additionally, `factorial(13)` faults under the encoding, corresponding to the `int` overflow the comment cautions against.
- **Not checked**: termination. The result addresses safety together with the returned value: whenever a run finishes, it finishes with `n!`. For `0 <= n <= 12` recursion plainly concludes after `n + 1` calls, yet that reasoning was not mechanised. Arguments outside `0..12` lie beyond the contract and went unverified. In C, `n < 0` recurses until the stack or `n - 1` overflows, and `n >= 13` overflows `n * factorial(n - 1)`.
- **Approximations**: none weaken what was proved. Each ledger entry is exact:
  - Overflow of a signed value is modelled as a fault, hence the proof additionally establishes that it never occurs.
  - Recursion is modelled as a recursive call.
  - The stack is unbounded in the model. Across the verified domain its depth never exceeds 13 frames, so the stack cannot run out in practice.

## Decisions taken

- The sole function, `factorial`, serves as the entry point. A harness `r = factorial(x)` invokes it. The input carries the name `x` solely because the model disallows a global sharing a parameter's name.
- Because `0 <= n <= 12` comes straight from the comment, it sits in `pre` and is not logged as an assumption. Hence the verdict reads "no bug found in the encoding" rather than "no bug found in the encoding, under assumptions".

## Evidence

- `Verify.lean`, theorem `factorial_ok : Holds spec prog`.
- `breeze_check.py`: `PASS factorial_ok (wp proof)`. This establishes the absence of `sorry`, the absence of `native_decide`, and that the sole axioms used are `propext`, `Classical.choice`, and `Quot.sound`.
- Spec frozen prior to the first proof attempt, then re-frozen several times (see `LEDGER.md`): `Wf` reclassified as `Prop`, namespace renamed to `BreezeRuns`, and finally re-frozen at `5d9f9b3b907a22109c8ceb0d10af104f2b79552798fdd1761726febc9a5d804c` after replacing the `LhlSkill` support library with upstream `LHL.Interp.Entry`.
- Proof outline: a single recursive contract for `factorial(a)` with `0 <= a <= 12`. It states that the function returns `a!` and alters nothing outside its frame except `ret_factorial`. The recursive call applies the contract to itself, which is the recursion rule for partial results. The bound `a * (a-1)! <= 2^31 - 1` is verified for each of the 12 values `a = 1..12`.
- Native sanity check, not the comparative native-run check (no `difftest/`: the encoding was not run against the native code, only the C function was compared with arithmetic; no replay, since there is no counterexample): `native_check.c` builds with `prog.c` under `gcc -ftrapv` and compares `factorial(n)` with `n!` computed in 64 bits for `n = 0..12`. It printed `all 13 values agree`.

## Trust

| what | basis |
|---|---|
| the encoding | written by the LLM; see `LEDGER.md` |
