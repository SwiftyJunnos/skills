# Translating a program into the while-language

Every encoding requires an explicit connection to the source's values, state, effects, and outcomes. To support a source claim, a proof must include every relevant source execution and fault across the stated domain. Counterexamples still demand native replay. Treat the recipes below as starting points, not as certificates of exact translation.

## Ledger classes

Document each nontrivial construct and each restriction in `LEDGER.md`, together with evidence for its class. Classes are judged relative to the entry domain, build mode, and spec observations.

| class | required relation | interpretation of a proof | interpretation of a counterexample |
|---|---|---|---|
| **exact** | corresponding executions, state changes and faults on the stated domain | supports a source claim only if the correspondence argument holds | candidate until replay confirms it |
| **over** | includes all relevant source executions and faults, possibly more | supports a source claim under the documented correspondence | may be an added behaviour; replay it |
| **under** | retains only a documented subset of source executions | covers only that subset | replay the witness and establish that its path/input is legal |
| **divergent** | no adequate correspondence established | no source claim without a separate argument | no source claim without replay |

Prefer an exact encoding with evidence or a sound over-approximation. Never infer either class from `HAVOC` usage or from agreement across a finite test set. `ASSUME` may express an established source contract, yet an unevidenced assumption deletes behaviours and constitutes an under-approximation.

## State and effects before return values

Return-only havoc is sound solely where evidence shows the omitted operation leaves relevant state unchanged and cannot introduce any omitted fault or observable effect. Check its arguments, evaluation order, mutations, aliasing, allocation, exceptions, callbacks, and external effects. Document the state/effect frame and its justification across the whole checked domain.

Otherwise, model both sound nondeterministic effects and results: updates to every affected scalar/array, possible faults, and correlations observed by later calls. Where the while language cannot express that relation, restrict the domain explicitly or mark the construct divergent; never label a return-only stub over-approximating. Facts following havoc must derive from source contracts or implementation evidence, not from the proof goal that would benefit from them.

## Common recipes

| source | while-language recipe | conditions to establish |
|---|---|---|
| functions and early returns | `Proc`; `RETURN e` (or `RET` for `void`); the caller takes the value with `"x" ::= CALL "f" [args]` | the caller's locals come back unchanged and the callee's global and array writes persist, as in the source; a value-less exit into `x ::= CALL` faults `noReturnValue` |
| calls nested inside expressions | lift into locals (`"t" ::= CALL …`) | source evaluation order and short-circuiting survive; where order is unspecified, include all relevant orders or prove order independence |
| assertions | `ASSERT c` | the chosen build enables it; operands are evaluated and failure behaviour preserved |
| for loops and `break` | explicit `WHILE` counter; guard flag for `break`, with `WHEN` skipping the rest of the body | bounds, increments, return paths, and operand effects agree |
| boolean values | unbounded integers `0`/`1`, tested via `!=? 0` | source truthiness and evaluation effects get represented |
| fixed integer arrays, lists, or slices | global array plus explicit length | bounds, aliasing, mutations, and identity receive accounting |
| arrays passed into helpers | helper reads the named global; specialise per array where needed | actual arguments, aliases, and recursive/reentrant calls never share incorrect storage |
| function-local arrays | dedicated global array | lifetime, initialization, and reentrancy are represented; non-recursion alone does not prove the frame |
| records consisting of integers | one scalar for each field | identity, layout, and omitted-field effects stay unobservable |
| scalar inputs | global scalars in `ints` (read `G "x"`), range in `pre` | range is justified by source type and caller domain |
| objects, floats, strings, dicts, sets, library/system calls | nondeterministic abstraction covering results **and effects** | apply the state/effect analysis above; length/hash/result havoc alone never suffices as a general abstraction |
| recursive calls | self `CALL` (`"t" ::= CALL "f" [...]` inside `f`) | call frames and storage model stay valid; termination remains a separate claim |
| dynamically growing lists | fixed capacity with explicit length; bounds assertion precedes append | a proved bound covers every source run, or the ledger records a restricted domain; capacity faults introduced by the encoding are not automatically source faults |
| arbitrary input limits such as `n ≤ 1000` | `pre` or harness `ASSUME` | classify excluded inputs as under unless the source contract already excludes them |

## Python

| source | recipe | conditions to establish |
|---|---|---|
| Python built-in `int` | unbounded `Int` | no overloaded operation or omitted runtime-limit behaviour touches the claim |
| `a // b`, `a % b` | `Idioms.pyFloorDiv`: Euclidean `/` when `b > 0`, negate both when `b < 0` | built-in integer semantics hold; `b = 0` faults like `ZeroDivisionError` |
| `xs[i]` | `A "xs" (V "i")`; for negative indices, translate to `len + i` | both negative and positive bounds checked; source list aliasing preserved |
| uncaught `IndexError`, `KeyError`, `ZeroDivisionError` | matching language fault or `FAIL` | fault denotes the same failure for the spec; lookup/hash/equality effects remain included |
| caught exceptions | flag tested after the call (`Idioms.tryLookup`) | every relevant raise included; state changes before the raise preserved |
| `len`, `abs`, `min`, `max` | length global or conditional branch | built-in operation rather than overloaded method; relevant values and effects retained |
| hash or random results | `HAVOC` plus evidenced contract | frame established; relevant correlations across calls included |
| comprehensions and generators | explicit looping | evaluation timing, laziness, exceptions, and effects match; eagerly filling an array is generally not equivalent |

## C

When the semantics is installed (breeze itself needs none), also follow the translation notes in its `Languages/C/README.md`. Before selecting a recipe, fix widths, signedness, conversions, and the target/build mode.

| source | recipe | conditions to establish |
|---|---|---|
| signed integer arithmetic | unbounded result with range `ASSERT` (`Idioms.i32Add`) | source promotions/conversions applied and every potentially overflowing operation checked; faults denote source UB candidates |
| unsigned integer arithmetic | width-correct `BV` operations (`LHL.BV`, `Idioms.u32Ops`) | width, conversions, and input representation agree |
| signed division and remainder | `Idioms.truncDivI32`; adapt the minimum-value guard for wider types | zero plus `MIN / -1` and `MIN % -1` fault; `Idioms.truncDiv` alone is permitted only with evidence excluding that overflow pair |
| division with non-negative operands | Euclidean `/` | divisor is positive and all source operands/conversions are represented |
| pointer-based memory access | array/index pairing | object identity, aliasing, lifetime, provenance, alignment, and bounds get represented or explicitly excluded |
| out-of-bounds accesses | fault | object extent is known; crash is not required in C, so replay needs an adequate detector |
| `malloc(n * sizeof(int))` | explicit allocation success/failure plus object state | size arithmetic, failure, initialization, lifetime, and aliasing are modeled; a fresh initialized array of length `n` alone is not exact |
| null pointer dereferences | validity `ASSERT` | validity reflects actual pointer state and lifetime, not merely non-nullness |
| `__VERIFIER_nondet_int()` | typed `HAVOC` | source contract genuinely permits every value in that range and establishes the effect frame |
| `printf`, `scanf` | model observed effects, inputs, and failure outcomes | dropping output or havocing input is sound only for stated observations with an evidenced frame; operands still get evaluated |

## Rust

| source | recipe | conditions to establish |
|---|---|---|
| integer arithmetic in Rust | range assertions where overflow checks are enabled; width-correct wrapping otherwise | type, target, build profile, and operation are pinned; debug/release names alone never fix overflow semantics |
| `wrapping_add` | width-correct `BV.add` | widths and signed representation agree |
| signed division/remainder | `Idioms.truncDivI32`, with the corresponding guard for `i64` | zero and `MIN / -1` / `MIN % -1` panic irrespective of ordinary overflow-check settings |
| slice indices | read through global array | bounds, borrowing/alias effects, and panic handling preserved |
| `Vec<T>` | array plus length | fixed storage suffices only where allocation, growth, capacity, and identity leave the claim unaffected |
| range-based loops | explicit `WHILE` | endpoint semantics and increments preserved |
| `Option`, `unwrap`, `expect` | tag/value pair; assertion precedes reading a `Some` value | panic plus state/evaluation effects included |
| panics and assertions | `FAIL` / `ASSERT` | build-enabled behaviour and any recovery get represented |
| closures and iterators | known body inlined as a loop | captures, laziness, order, early exits, and effects preserved |
| trait objects and unknown generic implementations | nondeterministic results plus effects | return-only stubs require an evidenced frame; otherwise use a sound effects model or record a gap |

## The harness

Where the source lacks `main`, add a procedure that reads the input globals, calls the entry function, and stores its result in an output global:

```lean
def main : Proc where
  params := []
  locals := ["t"]
  body := "t" ::= CALL "f" [G "x", G "len"] ;; G "r" ::= V "t"
```

Inputs are global scalars in `ints`, while arrays use the size expressions in `arrays` (which may read global scalars, `("xs", G "len")`, but no array). `post` reads the output from the exit of `main`: `e.state.gv "r"`. Report the encoding's checked call shape and each condition in `pre`, kept separately from the source fidelity argument and the native comparisons.
