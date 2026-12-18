# max3.py: ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `int` parameters and results | unbounded `Int` | exact |
| `max2`, `max3` return values | native `RETURN e`, received by `"t" ::= CALL …` | exact |
| `max2(max2(a, b), c)` | hoisted inner invocation assigned to local `t` | exact |
| no entry point | harness `main`: global `r = max3(x, y, z)` | exact |

## Spec

| conjunct | source |
|---|---|
| `x ≤ r ∧ y ≤ r ∧ z ≤ r` | stated by docstring: "the largest" |
| `r = x ∨ r = y ∨ r = z` | stated by docstring: "the largest *of a, b and c*" |
| checks: `max3(1, 5, 3) == 5`, `max3(-2, -7, -2) == -2` | from the asserts; mutant `r = 3` rejected |

## Frozen

Run `breeze-freeze Verify.lean` ahead of the inaugural `max3_ok` attempt, and leave it untouched through completion:

frozen: 77f52c88f08eb39041d9a21d629edd69ed47aabdc58c462ce7d53fbc88287744

The checker now also covers the imports, i.e. the span beginning at the top of the file and ending with the specification, since helpers placed before `## Encoding` can alter how the specification is interpreted. Identical text, expanded region:

frozen: a43a48b00d7783519d60e2813f1dfa0f564a8f6b3f273ca690c63b091829b866

LeanifiedHL promoted `Wf` to a `Prop`, so the well-formedness `example` now reads `prog.Wf := Program.wf_of_wfKernel (by decide)`. `prog` and `spec` are unchanged:

frozen: 2d4a159a33c9e3d5c84aea883f1e5402845dbe74ac155b92231dfb14fad4148f

Clean rewrite of comments and formatting (`prog` and `spec` behaviour unchanged); re-frozen:

frozen: 05cbf1ddf6c97a08c33a3884eb4c36a0817610de33b50ff8c2fb32a090e6948b

Ported from LeanifiedHL to the open-source `LHL`: native return values replace the `ret_<f>` globals, inputs and `r` are global scalars (`G "x"`, `e.state.gv "r"`), `post` takes the `Exit` of `main`, and the well-formedness `example` is `checkProgram prog = true`. The claim is unchanged; re-frozen:

frozen: 9aa77e63e22e11175b59669ccae347d160ae7fc4a9f622b779264059c0a2dbb6

The support library `LhlSkill` was dropped for its upstream copy in leanified-hoare-logic: `LhlSkill.Entry` became the upstream `LHL.Interp.Entry` (`mkEntry`, `vals`, `arrs`, `runMain` and `not_holds_of_runMain*` now in `LHL.Interp`), and the namespace moved from `LhlSkill.Examples.*` to `Breeze.Examples.*`. `prog` and `spec` remain unaltered; re-frozen:

frozen: 818913cbf9d840d653959bb988297ed00edac71714322784c54553033b2420dc
