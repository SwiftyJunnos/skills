# Erlang divergences

## Initial reverse implementation (fixed)

Program: `lists:reverse([1,2,3])`. OTP: `OK [3,2,1]`. Initial Lean implementation
would reverse the accumulated reversed elements again, yielding `[1,2,3]`.
Cause: confusing `properRev`'s reversed accumulator with `prependRev`'s forward
construction. Fix: construct the proper list with `vals`, not `prependRev`.
The kernel unit test and handwritten `terms.erl` reverse case agree after the
fix. This was identified by inspection before a differential run.

## Empty ERL_COMPILER_OPTIONS (fixed)

Program: kind inventory escript. OTP stdout began `Ignoring bad term in
ERL_COMPILER_OPTIONS` before its JSON; frontend JSON decode raised an error.
Cause: an empty string is not equivalent to an unset compiler-options variable.
Fix: oracle.toml records `<unset>` and the fresh environment omits that variable.
No warning/output is stripped by the wrapper.

## Computational bounds (loud gap)

A tail loop requiring more than 100,000 dispatch iterations or 5,000,000 charged
steps can return `FUEL` in Lean while OTP returns `OK`. This is a divergence,
not discarded. Only FUEL versus TIMEOUT is undecided. The corpus is below these
bounds; no observed remaining conformance divergence. Very large decimal
rendering and deeply nested values can exceed the Lean subprocess timeout;
these are errors, never success claims. OTP heap safety-net kills are likewise
harness errors, not semantic outcomes.

## Order-dependent sibling exceptions (deliberate STUCK)

Program shape: `f({A,B}) -> 86400 * g(A) + h(B).` with `g` raising `badarith`
and `h` raising `function_clause` on the same input (both operands fail,
differently). OTP: `EXC error:a:badarith` (the compiler's chosen order). Lean:
`STUCK evaluation order`. Cause: Erlang leaves the operand order unspecified,
so the outcome is not determined by the language; the interpreter refuses to
pick one. This is intended, not fixed: a proof can never conclude a value or
exception for such an input, and a no-stuck theorem excludes it. Such inputs
are not used as conformance cases; programs whose siblings can raise different
exceptions only on these inputs are accepted (README, evaluation order).
