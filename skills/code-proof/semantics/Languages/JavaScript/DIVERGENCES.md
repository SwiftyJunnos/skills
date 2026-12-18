# JavaScript divergences

One entry per divergence found by any corpus: program, both outputs, cause, fix.
Newest last. None so far: every handwritten case agreed with Node 24.21.0.

Driver change found while writing the corpus (not a divergence): the driver
once dropped every interpreter `RANGE` case against any oracle outcome (7 of
the handwritten cases). The oracle now runs an instrumented copy that reports
`RANGE` itself (`Conformance/oracle/instrument.cjs`); `RANGE` is never dropped,
and those 7 cases agree.

Found by review, fixed in the frontend and oracle:

- `return 1e999 === null;`: node `OK false`, lean `OK true`. Acorn's value
  Infinity became JSON null and was translated as `null`. Fix: literals are
  classified by their `typeof` kind before JSON (acorn_dump.cjs `kind`), and a
  number's raw text must be a decimal safe integer (R infinity_literal,
  huge_literal, two_pow_53_literal).
- `function Number(){return 0;} function f(){return 1+1;}`: node `EXC TypeError`,
  lean `OK 2`. The oracle's instrumentation called `Number.isSafeInteger`, which
  the program rebound. Fix: the helper uses operators only and throws a plain
  marker object; every global of the pinned Node is a reserved name (R
  shadow_number, shadow_array_local).
- 601 functions `f_i(p0..p199) { return f_{i+1}(...) }`, no recursion: node
  `EXC RangeError` (stack), lean `OK 1`. Fix: a bound on the stack weight of a
  call path (README, "Limits"; R acyclic_deep_chain).

- `return null + 1;` (and `true < 2`, `-null`, `[1][[0]]`, `xs.slice(null)`,
  `Math.min(true, 2)`, `x++` on null): node `OK 1` etc., lean `STUCK ...`. Loud,
  but the frontend accepted programs that observe unmodelled coercions. Fix: a
  static kind checker (`Frontend/jstypes.py`) rejects every program with a
  coercion position not statically a Number; signatures are emitted and checked
  by `Js.run` (R null_plus ... narrowing_lost; HW typing).

Found by review:

- `let x = [0]; for (...5000) x = [x]; return (1)[x];`: node `EXC RangeError`
  (ToPropertyKey of the nested key overflows the stack), lean `OK undefined`; with
  a later `throw` the difference was masked (a wrong agree). Indexing a Number or
  boolean receiver skipped the key's conversion. Fix: indexing is accepted only on
  a receiver that is statically an array, with a key statically a Number;
  `Js.index` on a non-array is `stuck` (R index_scalar_key_mask,
  index_scalar_key_overflow, index_scalar_bool, index_scalar_null,
  index_maybe_array; the handwritten cases indexing scalars were removed).
- A 5000-digit literal crashed js2lhl (Python int() refuses > 4300 digits; exit 1,
  an `error`). Fix: the digit count is checked before int() (R long_literal).

Known gap between the oracle and the specification (not a divergence of the slice,
recorded for the trusted suite when it is added): V8 fails test262's
`built-ins/Array/prototype/concat/arg-length-near-integer-limit.js`
(measured on the pinned Node), outside the slice (`Symbol.isConcatSpreadable`).
