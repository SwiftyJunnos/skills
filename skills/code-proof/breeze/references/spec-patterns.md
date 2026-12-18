# Drafting the specification

```lean
def spec : LHL.Spec where
  pre := fun σ => ...          -- σ: an entry state (IsEntryState: inputs bound, arrays filled)
  post := fun σ e => ...       -- e : Exit, how main ended; e.state is its final state
```

By `LHL.Holds spec prog`, we mean that `main` exists and that each entry state meeting `pre` produces fault-free encoded behaviour, with each **terminating** run of `main` ending in an exit `e` meeting `post σ e`. Across the full claim it establishes neither termination nor fidelity to the source. During an interpreter evaluation, running out of fuel alone does not constitute a counterexample.

## Where each part comes from

Express each required property as a conjunct and link it to the informal specification or to a source contract recorded in `LEDGER.md`. Concrete tests exercise specific instances and may reveal ambiguity; turning one isolated example into a universal requirement without supporting justification is not permitted. Any interpretation lacking an explicit source should be logged as a choice, rather than treated as an established requirement.

| informal | while language |
|---|---|
| yields the maximum value | `∀ k < len, a[k] ≤ r` **and** `r` is among the inputs: that second part is commonly omitted |
| yields the position of … | `0 ≤ r ∧ r < len` before anything about `a[r]` |
| in sorted order | `∀ i j, i < j → j < len → a'[i] ≤ a'[j]` |
| is a rearrangement of the input | a multiset equality, `List.Perm (e.state.arr "a") (σ.arr "a")` |
| leaves `xs` unchanged | `e.state.arr "xs" = σ.arr "xs"` |
| fails when the input is empty | not a `post`: an empty input in `pre`'s complement is unchecked; a spec that requires the raise needs a flag |
| type of an input (`u32`, `usize`, non-empty slice) | a conjunct of `pre` |
| a test `f(3) = 6` | not a conjunct: a check (below) |
| behaviour not specified (ties, ordering among equal keys) | leave it unconstrained; avoid fixing incidental source behaviour |

A **functional model** often provides the clearest `post`: a Lean `def` that calculates the expected result, `e.state.gv "r" = model (σ.gv "n")`. Simplicity and obvious correctness matter here, since this definition belongs to the claim itself rather than to its proof. Where library functions express the idea directly, prefer them, such as `List.sum` or `List.foldl`. `List.filter` and `==` on `Int` or `Option Int` are fine too; the audit refuses `Classical.choice` only in the data of `spec` and `prog`, not in library lemma proofs they cite.

## Reading the state

- Take inputs from `σ` and outputs from the exit `e`: `σ.gv "len"`, `e.state.gv "r"`. The harness `main` stores the result in a global; `e.retVal` is `main`'s own return value (normally `none`).
- For array element `k` (a `Nat`), use `(σ.arr "xs").getD k 0`. Range the quantifier over `k < (σ.arr "xs").length`, or over `k < len` where `pre` relates the length to `len`.
- Expressions involving `max`, `min` on `Int`, `List.sum`, `List.Perm`, `∀`, and `∃` are permitted, because `pre` and `post` accept any Lean `Prop`.

## The two spec checks (before any proof)

Both checks belong in `Verify.lean` and are compiled together with the rest of the file.

1. `post` accepts every test's expected output:
   ```lean
   example : spec.post (input 1 5 3) (.ok ((input 1 5 3).updGVar "r" 5)) := by
     simp only [spec]; decide
   ```
2. `post` rejects a plausible wrong output for each test (off by one, wrong element, unsorted):
   ```lean
   example : ¬ spec.post (input 1 5 3) (.ok ((input 1 5 3).updGVar "r" 3)) := by
     simp only [spec]; decide
   ```

Here `input` builds a concrete entry state with `LHL.Interp.mkEntry` (`syntax.md`, `examples/max3-python`).

If a `post` satisfies 1 but not 2, it is too permissive. Repair it prior to step 4.

For `decide` to work, `post` must be decidable over concrete states; bounded `Nat` quantifiers qualify (for example `∀ k, k < 3 → …`). Handling an unbounded quantifier calls for proving the check via `simp` and `omega`, or testing a decidable instance of the identical formula.

## Freeze

After both checks pass, execute `bin/breeze-freeze Verify.lean` (which hashes everything from the imports through the `## Specification` section) and insert `frozen: <hash>` into `LEDGER.md`; `breeze_check.py` then compares the file with the latest such line. Convention fixes the theorem statement as `LHL.Holds spec prog`, or its negation. Once a proof has been attempted, the encoding or spec may only be changed to correct a mistake revealed by the checks or a native run; in that case, record the fresh hash and reason and disclose the change in the report. A proof failure alone never justifies weakening the spec.
