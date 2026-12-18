# factorial.c: ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `int factorial(int n)` | procedure `factorial`, param `n`; result returned natively (`RETURN e`) | exact |
| recursion `factorial(n - 1)` | `CALL "factorial"` on itself | exact |
| `n * factorial(n - 1)` | call hoisted into local `t`, then `n * t` | exact |
| `n - 1` (`int`) | unbounded `-` behind `ASSERT` of the `int` range | exact: overflow is UB, encoded as a fault |
| `n * t` (`int`) | unbounded `*` behind `ASSERT` of the `int` range | exact: overflow is UB, encoded as a fault |
| `n == 0` | `V "n" ==? 0` | exact |
| no entry point | harness `main`: global `r = factorial(x)`; input global `x` | exact |
| the C call stack (depth ≤ 13 for `n ≤ 12`) | unbounded recursion | exact on the checked domain: 13 frames cannot exhaust a stack |

## Spec

| conjunct | source |
|---|---|
| `pre`: `0 ≤ x ∧ x ≤ 12` | comment: "Requires 0 <= n <= 12"; SPEC.txt: "for every n its comment allows". This is the documented contract, not a narrowing |
| `post`: `r = fact x` with `fact 0 = 1`, `fact (k+1) = (k+1) * fact k` | comment: "Return n! = 1 * 2 * ... * n, with 0! = 1" |
| checks: `factorial(0) = 1`, `factorial(5) = 120`, `factorial(12) = 479001600` | tests.json. The encoding runs give these values, and `post` accepts them and rejects the mutants `0`, `24`, `39916800` |
| extra encoding check: `factorial(13)` faults | the overflow the comment warns about |

## Frozen

The freeze was taken with `breeze-freeze Verify.lean` once the encoding and specification checks compiled, and prior to any attempt at the proof:

frozen: bd0adc4833fc939d34e59eb634afdce6d61edea1c4caf579985949f84ca97b95

Subsequently the checker was extended to hash the imports as well — everything from the head of the file through the end of the specification — since helper definitions placed before `## Encoding` could alter the meaning of the spec. With identical text, the hashed region grew:

frozen: 5ad61c14dde7b61bbcf32d338114d301df6b174ab6c5468146bf46237fed98ad

LeanifiedHL changed `Wf` into a `Prop`, so the well-formedness check became `prog.Wf := Program.wf_of_wfKernel (by decide)`. Neither `prog` nor `spec` changed:

frozen: 133e0e269d62e946d4fe8ff7ed0d0124f43b723c9cb12017f7ce0e132f2fe41c

For the breeze lane the namespace was renamed from `LhlRuns` to `BreezeRuns`, leaving `prog` and `spec` untouched. Re-frozen:

frozen: 9b139f77074b79b9fb02c70e0a8f830e775e13dd2284d7f3904ce7e77ccec07c

Clean rewrite of comments and formatting (`prog` and `spec` behaviour unchanged); re-frozen:

frozen: a2fd2bf7d6c0206e24cf1a0297c0a5dac6192f7f524e4c70c9edc349fd922538

Ported from LeanifiedHL to the open-source `LHL`: `factorial` returns natively (`RETURN e`, `"t" ::= CALL …`, no `ret_factorial` global), `x` and `r` are global scalars (`G "x"`, `e.state.gv "r"`), `post` takes the `Exit` of `main`, the test checks run the kernel-reducible reference interpreter (`LhlSkill.runMain`), and the well-formedness `example` is `checkProgram prog = true`. The claim is unchanged; re-frozen:

frozen: 1a4d7b7637d0ac9301d0ca3e828ff3c585cbe8f8fb12456665bdce4fd1694d9a

The support library `LhlSkill` was dropped for its upstream copy in leanified-hoare-logic: `LhlSkill.Entry` became the upstream `LHL.Interp.Entry` (`mkEntry`, `vals`, `arrs`, `runMain` and `not_holds_of_runMain*` now in `LHL.Interp`, opened in place of `LhlSkill`). `prog` and `spec` remain unaltered; re-frozen:

frozen: 5d9f9b3b907a22109c8ceb0d10af104f2b79552798fdd1761726febc9a5d804c
