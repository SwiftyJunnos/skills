# Kotlin

A first slice of Kotlin/JVM: top-level functions over `Long`/`Int`/`Boolean`,
nullables, `List<Long>`, owned `MutableList<Long>` and `Pair`, run in Lean and
agreeing with the pinned compiler and JVM. Anything outside the slice is rejected by
the frontend (exit 3, `REJECT <reason>`); nothing is translated silently.

## Parts

| Part | Where |
|---|---|
| Pin | `oracle.toml`: kotlinc 2.4.21 (K2), `-language-version 2.4 -api-version 2.4 -jvm-target 25 -Xassertions=jvm`, Temurin 25.0.4.1+1, `java -ea`, a fixed environment |
| Semantics | `Semantics/{Value,Syntax,Interp}.lean` (namespace `Kotlin`): its own interpreter, kernel-evaluable, structurally recursive on fuel |
| Frontend | `Frontend/kt2lhl.py` on `Frontend/FirDump.kt` (a K2 compiler plugin dumping the resolved FIR tree), class table `Frontend/kinds.py`, toolchain checks `Frontend/toolchain.py` |
| Oracle | `Conformance/oracle/{hooks.py,Oracle.java}`: compiles the program with the pinned compiler, runs each case in its own JVM |
| Harness | `tools/Harness/Kotlin.lean`: renders outcomes as `Oracle.java` does |
| Tests | `Tests/Interp.lean`: `#guard`s and `decide +kernel` runs |
| Corpus | `Conformance/handwritten/*.kt` (cases on `// lhl-case:` lines), `Conformance/reject/*.kt` |

Run: `ci/check.sh Kotlin` (needs the pinned compiler distribution at `$LEANSEM_KOTLINC`,
default: the one of `kotlinc` on PATH, and the pinned JDK at `$LEANSEM_JDK`,
default: the JDK of `java` on PATH).

## Outcomes

`OK <value>` with `Int`/`Long` values in decimal, `true`/`false`, `null`, lists
`[a,b]`, pairs `Pair(a,b)`, `Unit`; `EXC <simple class name>` for an exception
escaping the call. Case arguments are JSON, converted by the called function's
parameter types (a JSON array becomes a fresh `java.util.ArrayList<Long>`).

## The slice

Top-level functions of one file (no package, imports, classes or properties).
Types `Int`, `Long`, `Boolean`, `Int?`, `Long?`, `List<Long>`, `Pair<A, B>` of
those, `Unit`, and `MutableList<Long>` under the ownership rule below. Locals
(`val`, `var`, destructuring `val (a, b) = p`); blocks as expressions; `if`/`else`,
`when` without a subject; `while`, `do`-`while`, `break`, `continue`, `return`;
`+ - < <= > >= == != ! && || ?: !!`, unary `-`, `++ -- += -=` on locals;
`toInt()`, `toLong()`, `minOf`, `maxOf`, `Int`/`Long` `MAX_VALUE`/`MIN_VALUE`;
`require`, `check`, `throw C()`/`throw C("...")` for `IllegalArgumentException`,
`IllegalStateException`, `IndexOutOfBoundsException`, `NullPointerException`,
`UnsupportedOperationException`, `ArithmeticException`, `RuntimeException`;
lists: `listOf`, `emptyList`, `size`, `isEmpty`, `[i]`/`get`, `subList`,
`toList`, `toMutableList`, `+` (a list or an element), `==`; `Pair(a, b)`,
`a to b`, `first`, `second`; calls of the file's functions.
`Frontend/FEATURES.md` classifies all 368 FIR element classes of the pinned
compiler; calls are matched by FIR's resolved callable id (a user function named
`minOf` is the user's: `handwritten/shadowing.kt`).

Value model: lists are values. A `MutableList` is a local `val` initialised by
`mutableListOf(...)` or `toMutableList()`, changed only by the statements
`add`, `addAll`, `set`, `x[i] = e`, `x += e`, `x += c`, and otherwise read only
as the receiver of `size`, `isEmpty`, `get`, `toList`, `+` or as the list
argument of `addAll`/`+=`/`+` (copied at once, `addAll` of itself included).
It is never passed, returned, stored, compared, viewed by `subList` or assigned,
so no other name sees it; every other list is never mutated after it is made. So
aliasing, `subList` views of a mutable list and `ConcurrentModificationException`
are not observable, and a `subList` of a read-only list equals a copy. What is
observable is the JVM class of a list, which decides some exceptions; `LKind`
keeps it: `java.util.ArrayList`, its views and `SingletonList` (`get` out of range:
`IndexOutOfBoundsException`; `subList`: `from < 0` or `to > size`
`IndexOutOfBoundsException`, then `from > to` `IllegalArgumentException`),
`Arrays$ArrayList` from `listOf(a, b, ...)` (`get`: `ArrayIndexOutOfBoundsException`),
kotlin's `EmptyList` from `emptyList()`, `listOf()` and `toList()` of an empty
list (`subList` other than `(0, 0)`: `IndexOutOfBoundsException`).

## Fits Core/?

No. Core (the C++/Rust interpreter) models C-style objects, lvalues, a byte-level
memory and undefined behaviour; Kotlin/JVM has none of these: no UB, references
to library objects whose JVM class decides exceptions, nullable types, and
exceptions as outcomes. As Python, Java and JavaScript do, Kotlin has its own small
interpreter. The value model above (lists as values, mutation only of an owned
local) is what makes it small; the Java slice's heap model is the route if a
later slice needs aliasing.

## Limits

- **Integers**: `Int` 32-bit and `Long` 64-bit two's-complement, wrapping exactly
  (`wrap32`, `wrap64`; JVM `iadd`/`ladd`); `toInt()` keeps the low 32 bits.
  Literals are decimal only and range-checked on their raw text (the source must
  be printable ASCII so the compiler's offsets index it exactly); operations on
  integer literals that the compiler folds (`2147483647 + 1` as a `Long`
  initialiser) are rejected, as are unsigned literals.
- **Recursion and stack depth**: rejected statically. Recursion (a cycle in the
  call graph), call chains deeper than 64 functions (checked with an explicit
  stack, for any number of functions), functions with more than 32 parameters or
  256 locals and expressions nested deeper than 200 are rejections, so no program
  reaches the JVM's stack limit (`StackOverflowError` is not modelled). The bound
  is frame-size aware: the frontend reads every method's `max_stack` and
  `max_locals` from the class files the pinned compiler wrote, models a frame as
  `256 + 9 * (max_stack + max_locals)` bytes, and rejects a call chain whose
  frames add up to more than 512 KB, half the pinned JVM's 1 MB default thread
  stack. `Conformance/frame_measure.py` measures it on the pinned JVM: frames of
  (4, 4), (104, 122), (462, 512) slots overflow after 7862, 506, 128 calls, i.e.
  133, 2072, 8192 bytes a frame, against 328, 2290, 9022 modelled.
  `handwritten/limits.kt` runs at the static bounds, `handwritten/heavy_stack.kt`
  at about 443 KB of the budget (both agree), and `reject/heavy_frames.kt` (64
  frames of about 8.8 KB) is rejected. The frontend checks the FIR tree's depth (at most
  2000) iteratively before walking it, and a program the pinned compiler itself
  cannot compile is a rejection, never a frontend crash: its stack overflows
  (`reject/compiler_stack.kt`), a method over 64 KB of bytecode
  (`MethodTooLargeException`, `reject/method_too_large.kt`), a class over its
  constant-pool limit (`ClassTooLargeException`), any other compiler exception,
  or no result within `KOTLINC_TIMEOUT` (600 s) are each `REJECT kotlinc failed: ...`.
- **Program size**: the translation sets Lean's `maxRecDepth` before its
  definitions, so long lists of statements or elements elaborate
  (`handwritten/large.kt`: a 2000-element `listOf`, 2000 statements, 1000 early
  returns). More than 200 functions are a rejection: the module's lookup
  theorems take time quadratic in their number (150, 200, 250 and 400 trivial
  functions elaborate in 17, 31, 46 and 113 s on a loaded machine, against the
  driver's 300 s); `handwritten/many_functions.kt` (200) agrees,
  `reject/too_many_functions.kt` (201) is rejected.
- **List size**: lists beyond `maxListLen` = 2^20 elements are `RESOURCE` on the
  Lean side, dropped only against an oracle value, `OutOfMemoryError` or timeout.
- **Fuel**: 10^7 per case; `FUEL` is dropped only against an oracle `TIMEOUT`
  (30 s per case).
- **Evaluation time**: the Lean interpreter appends to a list in time linear in
  its length, so a loop of `add`s is quadratic: 150000 appends agree, 400000
  exceed the driver's 300 s (`lean-timeout`, a loud `error`).
- **Box identity**: `===`/`!==` are rejected; `==` on `Int?`/`Long?` is `equals`.

## Gaps

Everything else is a rejection: `*`, `/`, `%`, bitwise operators, other integer
types (`Byte`, `Short`, `Char`, unsigned), floating point, strings and templates,
arrays, `for` loops and ranges, `when` with a subject, lambdas and higher-order
functions, classes, objects, data classes, interfaces, enums, properties, generics
beyond the slice's types, extension functions, default and vararg parameters,
named arguments out of parameter order, `try`/`catch`, safe calls `?.`, casts and
`is`, labels, other list methods (`remove`, iterators, `map`, `filter`, ...),
`error()`, `require` with a message lambda, `java.util.ArrayList` constructors,
imports, annotations. No generator or trusted suite yet (the box-test
selection of the pin is `corpora/` work for a later slice); `Conformance/mutants.py`
has two mutants.
