# Reporting the result of a breeze run

Intended for a reader familiar with the source but not Lean, `REPORT.md` opens with `# <entry function> — breeze lane: <outcome>`, where the entry function comes from `INPUT.md`. Keep the encoding result distinct from whatever native source evidence demonstrates.

## Outcomes

Only after `breeze_check.py` reports `PASS` for its semantics may a theorem be cited. Ledger classes denote evidenced correspondence on the stated domain, rather than labels derived from a recipe.

| Checked theorem | Ledger / source evidence | Outcome |
|---|---|---|
| `_ok` | exact/over entries only | **no bug found in the encoding** |
| `_ok` | under entries | **no bug found in the encoding, under assumptions**; list the retained domain/paths |
| `_ok` | divergent entries without an adequate argument | **inconclusive** about the source; report the encoding theorem separately |
| `_not_ok` | unchanged source, legal witness, and native evidence of the claimed violation | **bug confirmed**; describe which native execution matches the candidate |
| `_not_ok` | evidence that the encoded witness is impossible or the claimed violation is spurious | **spurious counterexample**; identify the abstraction/error and proposed refinement |
| `_not_ok` | replay unavailable, inconclusive, broken, insufficiently observed, or only a nondeterministic miss | **bug suspected**; state the missing evidence |
| no checked theorem; concurrent semantics (`sc`) | no explicit `Reach` counterexample and no proof within budget; no search ran | **no counterexample found (not a search)** |
| no checked theorem within budget otherwise | — | **inconclusive** |

Where multiple semantics apply, place a table at the top with one row per semantics: **semantics**, **outcome**, **evidence**. Choose the strongest headline outcome supported, in this priority: **bug confirmed**, **bug suspected**, **spurious counterexample**, **no bug found in the encoding** (including any qualifier), **no counterexample found**, and finally **inconclusive** where no stronger outcome applies. Keep the concurrent no-search label in its own row: it records that no interleaving was explored systematically, never that none fails. A headline must never upgrade a row or extend its claim to another semantics.

A divergent `_ok` result may carry a no-bug-found label solely when an explicit argument shows divergence cannot influence the admitted inputs or property; the result remains qualified. No outcome certifies source correctness. A proof establishes safety and the postcondition for terminating **encoded** executions, while termination, deadlock freedom, and source fidelity all remain unestablished.

In automatic bug-hunting mode, **bug confirmed** also demands that `repro_original.sh` exhibit the bug via the unchanged original project's build and entry point. Demonstrating it only on a copied or extracted function yields **bug suspected**. Failure to reproduce does not alone constitute evidence of a spurious candidate, particularly for nondeterministic code or unobserved C UB.

## Native replay

Before executing anything, apply the approval and verified-isolation rules from `SKILL.md` and `BREEZE.md`. `bin/breeze_replay.py <run dir>` builds and runs helpers but does not isolate their effects. It summarizes as `REPRODUCED`, `NOT REPRODUCED`, `NOT RUN (...)`, or `ERROR (...)`. Examine the actual output and source path: both a generic failing test and a signal must be attributable to the witness rather than a harness defect. Where several helpers run, keep each result individually; the aggregate summary must not erase a failed or unrun check.

- **Python:** `replay.py` imports the unchanged module and invokes the entry. Use exit 42 for the claimed violation and 0 otherwise; any other exit indicates a harness error. For havoced values (hash/random), search legal inputs instead of forcing an impossible value. The helper pins `PYTHONHASHSEED=0`; `examples/slot-python/replay.py` demonstrates the search.
- **Sequential C:** `replay.c` provides `main` and calls the function. The helper compiles with `gcc -g -O0 -ftrapv`, links `-lm`, and employs valgrind where available. The helper classifies exit 42 or a signal as reproduced, but attribution to the claimed source behaviour is still required. Absent valgrind, a normal exit becomes `NOT RUN`, since memory errors can remain silent. ASan/UBSan are not added by this helper, and arbitrary production build flags are not reproduced.
- **Rust:** `replay.rs` imports the unchanged source and contains a `#[test]`. Compilation uses `rustc --edition 2021 --test`; the helper classifies exit 101 or 42 as reproduced. Confirm the failed assertion/panic corresponds to the candidate, and note the profile difference from production.
- **Concurrent semantics (`sc`):** use `replay_sc.{py,c,rs}`. C builds each replay together with the non-replay `.c` files, `-pthread`, and ThreadSanitizer where the compiler/runtime permits. Keep unrelated drivers outside the run directory. A clean exit without ThreadSanitizer cannot rule out a race. Even with it, a race-free interleaving witness needs a driver that forces its schedule. Witness and replay requirements are detailed in `concurrent.md`.
- Missing toolchains, timeouts, compile/import failures, and detector gaps establish neither agreement nor a disproof. Report the command together with its blocker.

## Template

```markdown
# <entry function> — breeze lane: <outcome>

<Result for the encoding and, where established, the observed source behaviour. Encoding proofs never support an unconditional source claim.>

<!-- For several semantics only: one row per pick. -->
| Semantics | Outcome | Evidence |
|---|---|---|
| <semantics> | <scoped outcome> | <checked theorem and/or replay evidence> |

## Witness            (bug outcomes only)

- Call: `<legal input in source syntax>`.
- Claimed violation: <observed fault/value compared with the informal spec; for concurrent code, give the interleaving (the `Reach` steps per thread) and how it relates to the source>.
- Legality: <evidence from source contract/callers; entry is public or internal>.
- Replay: `<command>`, <source path plus revision/hash>, <exact output with detector>.
- Original-project reproduction (required in bug-hunting mode): <build and entry, command used, observed output>.
- Execution boundary: <approval basis, verified isolation, scratch-data scope>.
- Remaining uncertainty: <nondeterminism, harness failures, fault classes left unobserved, or none>.

## What was checked

- **Property**: <conjuncts in plain words and their informal-spec sources>.
- **Inputs**: <encoded call shape together with every precondition>.
- **Not checked**: termination; <under-approximated paths/domains and remaining limits>.
- **Native-run check**: <paired encoding/native inputs; numbers agreeing, disagreeing, and failing to run; actual build with detectors and limits; or reason it could not run. Source-only sanity checks and witness replays do not count as paired comparisons.>
- **Approximations**: <evidenced ledger relation; over-approximated effects/results; divergent entries with their argument or source gap, kept separately from the Lean theorem>.

## Fix                 (bug outcomes, when obvious; omitted in scout mode)

<Outside scout mode, optionally: a suggested fix, tested at most on a scratch copy and explicitly marked **not applied** and **not covered by the proof**. Never apply it to the code under check. Separate a proof-driven refactor from a confirmed defect and identify any separately checked scratch variant. Omit in scout mode and whenever no fix is suggested.>

## Evidence

`<Verify file>`, theorem `<name>` concerning the encoding; `breeze_check.py`: <verdict>; axioms: <list>. Freeze hash <hash>; <any corrected freeze together with its evidence/reason>.

## Trust

| what | basis |
|---|---|
| the encoding | agent-written; correspondence, restrictions and informal-spec mapping in `LEDGER.md` or the matching `LEDGER_<sem>.md` |
```

Retain every ledger alongside its report, covering approximation evidence, spec-to-source mapping, and freeze history. Frozen shipped examples must not be altered to conform to this template; note any historical example caveat separately.
