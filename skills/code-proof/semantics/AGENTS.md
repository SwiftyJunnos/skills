# Instructions for agents

This directory contains Lean semantics for real programming languages, kept inside the code-proof skill that consumes them in the parent directory. Proofs depending on these semantics treat them as trusted definitions. Since their sole support comes from matching the real compiler, the rules below admit no exceptions.

## Policies

1. **Fail-closed.** For each language feature, the frontend must either reject it with an error identifying the feature or model it accurately. Accuracy means matching every conformance suite and differential test in this repository. Silent incorrect translation is forbidden. Classify every AST node kind and conversion inside `Languages/<Lang>/Frontend/FEATURES.md`; anything left unclassified must raise an error.
2. **Evidence per construct.** Every newly accepted construct arrives with handwritten programs agreeing with the oracle, rejection programs covering its near misses (`// expect-reject: <reason>`), and, when the interpreter changes, a mutant that the corpus kills.
3. **Undefined behaviour** must appear as the outcome `ub`, never as a guess. Fix implementation-defined behaviour to the pinned compiler and target (`oracle.toml`) and record that choice.
4. **Never weaken a test.** Do not remove or relax a test, expected output, rejection reason, gate, or threshold in order to push a change through. When a test itself is wrong, flag it in the pull request; changes of that kind require a human reviewer.
5. **Divergences are logged** inside `Languages/<Lang>/DIVERGENCES.md`, capturing the program, both outputs, the cause, and the fix.
6. **No `sorry`, `axiom`, `opaque` or `native_decide`.**
7. **Model what is used.** Introduce constructs and library entries when verification requires them, and test them as thoroughly as available compute permits.
8. **Nothing project-specific.** The APIs, macros, and markers belonging to one project belong in that project's overlay, not in this directory.
9. **Third-party suites are fetched, never copied** into the repository, because of licences; `corpora/` pins them.
10. **Only public code.** Commit messages, documentation, comments, and test programs must not quote code that is not public. Present a case generically, for example "a service's read path" or "a sampled logging block".
11. **Docs state rules; history goes in commit messages.** Documentation, comments, and test programs should explain what holds and why, covering the rule, its cause, its fix, and the evidence within this repository. Commit messages carry who decided it, when, during which review or run, and which project it originated from. Reference only programs, files, and ids present here, and keep each DIVERGENCES.md numbered 1..N.

## Workflow

Agents develop on a local branch called `dev`; nobody waits for pushes or merges.

1. Commit to `dev`: keep one logical change per commit, such as one construct, one library entry, or one harness fix, together with its evidence, and ensure each commit independently passes `ci/check.sh` (`ci/check.sh <Lang>` for a single language). Projects build against the local clone at `dev`.
2. For a commit not yet upstream, amend it directly: `git commit --fixup=<sha>` followed by `GIT_SEQUENCE_EDITOR=: git rebase -i --autosquash origin/main`. Never append a separate "fix" commit for something that has not merged.
3. Publishing: push `dev` and open a single pull request covering everything on it that is absent from `main`. Each commit message should serve as its own record of change, stating what changed, the evidence, and corpus results before and after. Place changes to tests, `ci/`, `tools/`, `corpora/`, and oracle pins in their own pull request, since those need closer review.
4. CI executes the gates against the pull request. When they fail on CI but not locally, track down the cause rather than retrying blindly.
5. After the merge: run `git fetch origin && git rebase origin/main` on `dev`; the merged commits then disappear.

## Adding a language

Create `Languages/<Lang>/` containing the four parts, an `oracle.toml` specifying compiler, version, flags, and target, a `FEATURES.md` classifying the language's entire AST with everything rejected initially, and a harness implementing the `tools/` driver interface. Register it in the CI matrix at `.github/workflows/ci.yml`. Begin with integers and control flow, following the path C++ took. `Languages/_template/` provides the skeleton.
