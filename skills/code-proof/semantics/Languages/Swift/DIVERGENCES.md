# Swift divergences

Every disagreement between the Lean semantics and the pinned compiler found so
far: program, both outcomes, cause, fix.

## 1. A guard's else body saw the guard's own bindings

- Found by testing (60 probe programs: 16 divergences, all this one
  cause).
- Program: `func f() -> Int { let x = 99; guard let x = Optional(2), x > 4 else {
  return x }; return x }` (also `guard let x = o, x > 4 else { let x = x + 1;
  return x }`, `guard let x = x else { return x ?? 7 }`, several names).
- Outcomes: swift `OK 99`; Lean `OK 2` (others: `STUCK read of unassigned local`,
  a missed trap, a wrong Boolean).
- Cause: `swift2lhl.py` declared a guard's bindings in the enclosing scope while
  translating its conditions, before its else body, so names in the else body
  resolved to the bindings. In Swift the else body sees the enclosing names; the
  bindings are visible to later conditions and after the guard only.
- Fix: the conditions are translated in a scope of their own, the else body
  outside it, and the bindings are added to the enclosing scope afterwards.
  `handwritten/scopes.swift` carries the twelve programs and if/while
  counterparts (30 cases, all agree).

## 2. Integer literals read from a one-token range

- Program: any literal with more than one character, e.g. `let a =
  9223372036854775807` (`handwritten/integers.swift`).
- Outcome: the frontend rejected it (`integer literal 9 (only decimal literals)`),
  so no wrong value, but the frontend accepted only one-digit literals.
- Cause: the dump's source range of a node runs from the start of its first token
  to the start of its last, not to its end.
- Fix: the literal is the source token starting at the range's last position
  (`[0-9A-Za-z_]*`, so hex, binary, octal and underscores are seen and
  rejected), with an optional `-` before it.

## 3. Found by review: three loud failures

None was a wrong agreement; each was a crash, a failed oracle build or `STUCK`.

- **Initializer arity before the initializer.** Program: `func f() -> [Int] {
  return Array<Int>() }` (also `Int()`, `Bool()`, `Array(repeating: 2, count: 3)`).
  Outcome: frontend exit 1 (`ValueError: not enough values to unpack`), no
  oracle run. Cause: `call` destructured a `constructor_ref_call_expr`'s
  arguments as exactly one before checking its USR. Fix: the USR is checked
  first, then the arity and labels; `reject/{empty_array_init,zero_int_init,
  zero_bool_init,repeating_init}.swift` (exit 3, `initializer`). Subscripts
  likewise check the USR before the arity.
- **Keyword-named entry functions.** Program: ``func `if`(_ x: Int) -> Int {
  return x + 1 }``, case `if [2]`. Outcome: swift `swiftc failed: expected '{'
  after 'if' condition` (the oracle driver called `if(2)`); Lean `OK 3`. Cause:
  `hooks.driver` wrote the call unescaped. Fix: the driver calls every entry
  function in backticks; `handwritten/keyword_names.swift` (eight keyword
  names, 9 cases, agree).
- **`ArraySlice<Int>` parameters.** Program: `func f(_ xs: ArraySlice<Int>) -> Int
  { return xs.startIndex + xs.count + xs[1] }`, case `f [[10, 20, 30]]`.
  Outcome: swift `OK 23`; Lean `STUCK argument does not match the parameter type`
  (the parameter type `.other`). Cause: no case argument converts to a slice,
  but the frontend accepted the parameter. Fix: an `ArraySlice<Int>` parameter is
  a rejection (any function: a slice can only reach an inner function through
  an entry); `reject/slice_parameter{,_inner}.swift`.
- **Function count.** Program: 1200 trivial functions (`func f0() -> Int {
  return 0 }` ...), case `f0 []`. Outcome: swift `OK 0`; Lean `lean-timeout`
  (300 s).
  Cause: one `rfl` lookup theorem a function, each comparing names with all
  earlier ones, so elaboration is quadratic. Fix: more than `MAX_FUNCS` = 200
  functions is a rejection; `handwritten/many_functions.swift` (200, agree),
  `reject/too_many_functions.swift` (201).

## 4. Found by testing: loud failures, no wrong value

None was a wrong agreement; each was a frontend crash, a Lean elaboration error
or a documented bound.

- **Unnamed parameters.** Program: `func f(_ x: Int, _: Int) -> Int { return x }`
  Outcome: frontend exit 1 (`KeyError:
  'name'`: an unnamed parameter has no `name` in the dump). Fix: an unnamed
  parameter takes its slot and binds no name; `handwritten/unnamed_params.swift`
  (7 cases, agree), `reject/labeled_unnamed_param.swift` (`a _: Int`).
- **A type checker that does not finish.** Program: `let t0 = (x, x)`, `let t_i =
  (t_{i-1}, t_{i-1})` to depth 12, `return t11.0.0.0.0.0.0.0.0.0.0.0.0`
  Outcome: `swiftc` ran
  past the 600 s build timeout and `subprocess.TimeoutExpired` was a frontend
  exit 1. Fix: every run of a toolchain binary in the frontend (build,
  `-dump-ast`, `swift-demangle`, `llvm-objdump`) is bounded by `TOOL_TIMEOUT` =
  300 s, and its failure (a timeout, a crash, an unexpected exit) is a rejection
  (`REJECT swiftc failed: no result within 300 s`).
- **Programs too large to elaborate.** Programs: a 20000-element array literal
  a function of 12000 `s += i`. Outcome: Lean `maximum recursion
  depth` and `maximum number of heartbeats (200000)`, an `error`. Fix: the
  measured bounds `MAX_LIST` = 4000, `MAX_FUNC_NODES` = 40000, `MAX_NODES` =
  400000 (README, Program size); both programs are now rejections.
  `handwritten/large.swift` runs at the bounds,
  `reject/{long_block,long_array_literal,large_function}.swift` one past them.
- **FUEL against a trap.** Program: `for i in 5...n { s += i }; for i in n...5 {
  s += i }`, case `f [9223372036854775807]`. Outcome:
  swift `EXC trap`; Lean `FUEL`. Cause: the first loop's sum overflows after
  about 4.3 * 10^9 iterations, which the pinned binary runs in seconds (the
  oracle's limit is 30 s a case), far beyond the 10^7 fuel. Fix: none; the
  documented fuel bound, a loud divergence (`FUEL` is dropped only against an
  oracle `TIMEOUT`). A `while` loop of 2 * 10^7 iterations (swift
  `OK 20000000`, Lean `FUEL`) is the same bound.
- **Case arguments too large to elaborate.** Program: `func f(_ x: [Int]) -> Int
  { return x.count }` with a 30000-element case argument
  Outcome: Lean
  heartbeat or recursion-depth error on the case line, an `error`. Cause: the
  case line is elaborated after `end T`, outside the module's `maxRecDepth`;
  6000 elements elaborate, 10000 do not. Fix: none in the frontend (the program is
  fine; the case is the harness's input); the bound is documented (README,
  Evaluation time and case size). Setting the option for the case lines is a
  change to the oracle plug-in, which is protected.

## 5. Mutation fuzzing: four over-rejections of documented forms

Found by mutation fuzzing (`tools/langmutate.py`-style operators and an audit of the
frontend's checks on source text against `Frontend/FEATURES.md`). Each program is
valid Swift that the pinned `swiftc` compiles; the frontend rejected it although
the feature table admits it. None was a wrong value.

- **Leading zeros.** `return 077` (`REJECT integer literal 077 (only decimal
  literals)`). Swift has no leading-zero octal (octal is `0o77`): `077` is the
  decimal 77, and the program prints `77`. The `integer_literal_expr` row admits
  decimal literals. Fix: `DEC` accepts any run of decimal digits;
  `handwritten/leading_zeros.swift` (4 cases, agree).
- **Loop variables containing `try`, `case` or `await`.** `for entry in xs`, `for
  retry in xs` (`REJECT for case/await/try loops`): the check looked for the words
  anywhere before the loop's first `in`, so names, backticked names and comments
  containing them matched. Fix: only the first token after `for` (past spaces
  and comments, a backticked name excluded) decides; `for try`, `for await` and
  `for case` are still rejected. `handwritten/for_loop_names.swift` (4 cases).
- **The value `()`.** `return ()`, `let u: () = ()`, `()` as a statement (`REJECT
  tuple of type ()`). The feature table lists `()` among the slice's types. Fix:
  the empty tuple is `(.lit .unit)`, and a local may have type `()`;
  `handwritten/unit_values.swift` (2 cases).
- **Parenthesised patterns.** `for (x) in xs`, `let (x) = 5` (`REJECT for loop
  pattern pattern_paren`, `pattern pattern_paren in a declaration`). The
  `pattern_paren` row admits `(x)` around a pattern. Fix: parentheses around a
  loop or binding pattern, or a tuple pattern's element, are unwrapped;
  `handwritten/paren_patterns.swift` (3 cases).

Six mutants in `Conformance/mutants.py` restore each rejection; the new
handwritten programs kill all six.
