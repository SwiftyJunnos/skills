# Kotlin divergences

Every disagreement between the Lean semantics and the pinned Kotlin/JVM found so
far: program, both outcomes, cause, fix.

No wrong value or wrong exception class between the interpreter and the oracle
so far. The resource bounds of the Lean side show as loud divergences (never
dropped against an oracle outcome other than the ones `hooks.undecided` names),
and testing (138 probe programs, then more) found a frontend crash
and an unloadable signature, fixed below, and a frontend crash on programs the
compiler cannot write, fixed (6). Two expectations of the frontend's own
rejection corpus were wrong when first written (the frontend was right).

## 1. A loop of 10^7 iterations runs out of fuel

- Program: a `while` loop counting to 10000001.
- Outcomes: kotlin `OK 10000001`; Lean `FUEL`.
- Cause: the drivers' fuel (`hooks.FUEL`) is 10^7; each iteration costs fuel.
- Fix: none; a documented bound (README, Limits). `FUEL` is dropped only against
  an oracle `TIMEOUT`, so the case stays a divergence and is not in the corpus.

## 2. A list doubled 20 times, then an exception

- Program: `var xs = listOf(1L, 2L)`, `xs = xs + xs` 20 times (2^21 elements),
  then `throw IllegalArgumentException()`.
- Outcomes: kotlin `EXC IllegalArgumentException`; Lean `RESOURCE` (a list beyond
  `maxListLen` = 2^20).
- Cause: the Lean side's list bound, documented (README, Limits).
- Fix: none; `RESOURCE` is dropped only against an oracle value,
  `OutOfMemoryError` or `TIMEOUT`, so this stays a divergence.

## 3. A 9501-function call chain crashed the frontend

- Program: 9501 functions each calling the next.
- Outcomes: kotlinc compiles it; kt2lhl.py crashed (`RecursionError` in the
  recursive call-graph search of `check_calls`) instead of rejecting.
- Fix: `check_calls` searches with an explicit stack; the program is rejected
  (`call chain of 9501 functions, deeper than 64`); `reject/very_long_chain.kt`.

## 4. 128 Long parameters: an unloadable class

- Program: `fun f(p0: Long, ..., p127: Long)`.
- Outcomes: kotlinc compiles it; the JVM refuses the class
  (`ClassFormatError: Too many arguments in method signature`), an oracle error.
- Fix: at most `MAX_PARAMS` = 32 parameters (`reject/many_params.kt`;
  `handwritten/limits.kt` calls a 32-parameter function).

## 5. 2001 functions: the Lean module does not elaborate in time

- Found by review: 2001 trivial functions
  (`fun h0(): Long = 0L` ...), case `f []`.
- Outcomes: kotlin `OK`; Lean `lean-timeout` (300 s), elaboration alone over
  420 s (18001 functions likewise).
- Cause: the module proves one `rfl` lookup theorem a function, each comparing
  names with all earlier ones: elaboration is quadratic in the function count
  (150, 200, 250, 400 functions: 17, 31, 46, 113 s on a loaded machine).
- Fix: more than `MAX_FUNCS` = 200 functions is a rejection, checked after the
  other checks so a long call chain keeps its reason
  (`reject/too_many_functions.kt`, 201; `handwritten/many_functions.kt`, 200,
  agrees in about 35 s).

## 6. A method over 64 KB: the compiler's failure crashed the frontend

- Found by testing: one function of about 6000 `x += <literal>`
  statements, and a function with more distinct constants than a class's
  constant pool holds.
- Outcomes: kotlinc fails with `MethodTooLargeException` and
  `ClassTooLargeException` (ASM, while writing the class file), so the oracle
  has no program to run; kt2lhl.py exited 1 (`RuntimeError: kotlinc crashed`),
  an `error`, instead of rejecting.
- Fix: any failure of the pinned compiler in the frontend's compile step is a
  rejection naming its exception (`REJECT kotlinc failed:
  MethodTooLargeException: ...`), as is a compile taking longer than
  `KOTLINC_TIMEOUT` (600 s); `reject/method_too_large.kt` (17000 statements).
  Both programs now exit 3.
- The same check: `val m = mutableListOf(0L); while (i < n) { m.add(1L); i++ }`
  with `n = 400000` is a
  `lean-timeout` (300 s): appending is linear in the list's length, so the loop is
  quadratic (150000 agrees). Loud; documented (README, Evaluation time), not fixed.

## 7. `x == null` on a non-nullable value was rejected

- Found by mutation fuzzing: `fun f(a: Int): Boolean = a == null` (also `Long`,
  `Boolean`, `List<Long>`, with `!=`, and with `null` on the left).
- Outcomes: kotlinc compiles it (a warning: the result is constant) and the
  oracle returns `OK false`; kt2lhl.py rejected it (`REJECT == null on Int`),
  although the `FirEqualityOperatorCallImpl` row admits `==`/`!=` "with null".
- Fix: `equality()` admits `null` against a non-nullable `Int`, `Long`, `Boolean`
  or list, and `sameVal` gives `false` for `null` against a `Boolean` or a list
  (it already did for `Int` and `Long`); the compared value is still evaluated.
  `handwritten/null_compare.kt` (7 cases, agree); two mutants in
  `Conformance/mutants.py` (the rejection restored; `sameVal` stuck on `Boolean`
  and lists) are killed by it.

The rejection corpus expectations:

### `m.subList(...)` of an owned MutableList into an untyped `val`

- Program: `val m = mutableListOf(1L, 2L, 3L); val v = m.subList(0, 2); m.add(4L)`.
- Expected reason: `subList of a MutableList`; actual: `a MutableList initialised
  other than by mutableListOf or toMutableList` (the view's type is
  `MutableList<Long>`, so `v` is a MutableList local). Both reject.
- Fix: `reject/sublist_of_mutable_value.kt` carries the actual reason;
  `reject/sublist_of_mutable.kt` (`val v: List<Long> = m.subList(0, 2)`) the
  callable id `MutableList.subList`, outside the slice.

### The rejection reasons of a class, an extension function, a top-level property

- The FIR class table rejects these before the translator's own checks (the
  class, receiver parameter and default getter nodes), naming the group
  ("classes, objects, interfaces, enums and their members", "property accessors,
  delegation and backing fields"); the expectations now name those groups.
