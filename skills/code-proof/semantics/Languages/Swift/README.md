# Swift

A first slice of Swift: top-level functions over `Int`, `Bool`, `Int?`, `[Int]`,
`ArraySlice<Int>` and tuples of these, run in Lean and agreeing with the pinned
compiler. Anything outside the slice is rejected by the frontend (exit 3,
`REJECT <reason>`); nothing is translated silently.

## Parts

| Part | Where |
|---|---|
| Pin | `oracle.toml`: Swift 6.4.0 (ubi9 x86_64 tarball), `swiftc -Onone -swift-version 6 -module-name main`, a fixed environment |
| Semantics | `Semantics/{Value,Syntax,Interp}.lean` (namespace `Swift`): its own interpreter, kernel-evaluable, structurally recursive on fuel |
| Frontend | `Frontend/swift2lhl.py`: a full build, then `-dump-ast -dump-ast-format json`; node table `Frontend/kinds.py`, node inventory `Frontend/nodedefs.py`, toolchain checks `Frontend/toolchain.py` |
| Oracle | `Conformance/oracle/hooks.py`: builds the program with a generated `main.swift`, one process per case |
| Harness | `tools/Harness/Swift.lean`: renders outcomes as `String(describing:)` |
| Tests | `Tests/Interp.lean`: `#guard`s and `decide +kernel` runs |
| Corpus | `Conformance/handwritten/*.swift` (cases on `// lhl-case:` lines), `Conformance/reject/*.swift` |

Run: `ci/check.sh Swift` (needs the pinned toolchain at `$LEANSEM_SWIFT`, default:
the one of the `swiftc` on PATH).

## Outcomes

`OK <value>` with the value as `Swift.String(describing:)` prints it (`3`, `true`,
`nil`, `Optional(3)`, `[1, 2]`, `([0], Optional(2))`, `()`); `EXC trap` for every
runtime error (the process dies with SIGILL: overflow, division by zero, index or
range out of bounds, `nil!`, `precondition`, `fatalError`). Case arguments are
JSON (integers, booleans, `null`, arrays of integers), passed as Swift literals.

## The slice

Top-level functions of one file (no other declarations, no top-level code), with
unlabeled parameters (`_ x: T`; an unnamed `_: T` takes its argument and is
never read). Types `Int`, `Bool`, `Int?`, `[Int]`, `ArraySlice<Int>`
(not as a parameter type: no case argument is a slice), unlabeled tuples of
these, `()`. `let`/`var` locals, destructuring
`let (a, b) = t`; assignment, `+= -= *= /= %=`, `x[i] = e`, `x[i] op= e`,
`append`, `append(contentsOf:)`, `+=` on arrays; `+ - * / %` (trapping),
`&+ &- &*` (wrapping), unary `-`, comparisons, `== !=` (on `Int`, `Bool`, `Int?`,
`[Int]`), `! && ||`, `?:`, `??`, `!`, `Optional(e)`, `Int.max`, `Int.min`,
`min`, `max`; `count`, `isEmpty`, `startIndex`, `endIndex`, `a[i]`, `a[lo..<hi]`,
`Array(s)`, `+` of arrays, array literals, tuples, `t.0`; `if`/`else if`/`else`,
`guard`, `while`, `if let`/`while let`/`guard let` with further conditions,
`repeat`-`while`, `for` over `lo..<hi`, `lo...hi`, arrays and slices, `break`,
`continue`, `return`, `precondition`, `fatalError`, calls of the file's functions.
`Frontend/FEATURES.md` classifies all 189 concrete AST node kinds of the pinned
compiler; library operations are matched by the USR the type checker resolved
(a user function named `min` is the user's: `handwritten/shadowing.swift`).

Value model: every value is a value. `Array` and `ArraySlice` have value
semantics, and the slice has no classes, closures, `inout` parameters or globals,
so nothing is shared and copy-on-write is unobservable. An `ArraySlice` keeps the
indices of the array it was cut from (`[1, 2, 3][1..<3]` has `startIndex` 1, and
its index 0 traps). Operands and arguments are evaluated left to right, fully,
before the operation and its checks (measured: `xs[5] = spin()` and
`s += 1 + spin()` do not terminate; `m + 1 + spin()` with `m == Int.max` traps).

## Fits Core/?

No. Core (the C++/Rust interpreter) models C-style objects, lvalues, byte-level
memory and undefined behaviour. The Swift slice at `-Onone` has no undefined
behaviour (every check traps), its arrays are values with their own index
discipline (slices keep the base's indices), optionals are a sum type, and every
runtime error is one outcome (`EXC trap`). As Python, Java and Kotlin do, Swift has
its own small interpreter.

## Limits

- **Integers**: `Int` is 64-bit; `+ - * / %` and negation trap on overflow, `/ 0`,
  `% 0`, `Int.min / -1` and `Int.min % -1` trap; division truncates; `&+ &- &*`
  wrap (`wrap64`). Literals are decimal only (a leading zero is decimal: `077` is
  77), read from the source token (hex, binary, octal and underscores are
  rejected), and range-checked; constant
  expressions the compiler folds and rejects (`Int.max + 1`) are build errors,
  hence rejections. Only `-Onone` is pinned (`-O` drops `assert`, `-Ounchecked`
  removes the checks).
- **Recursion and stack depth**: rejected statically, frame-size aware. Recursion
  (a cycle in the call graph), call chains deeper than 64 functions, functions
  with more than 32 parameters or 256 locals, and expressions nested deeper than
  200 are rejections. The frontend measures every function's frame in the
  compiled binary (its prologue's pushes and `sub $N, %rsp`, by the toolchain's
  `llvm-objdump`) and rejects a call chain whose frames, plus 256 bytes each, add
  up to more than 4 MiB, half the oracle's 8 MiB stack (`hooks.STACK_BYTES`,
  set with `setrlimit`). `Conformance/frame_measure.py` measures the model on
  the pinned compiler: frames of 96, 1088 and 4128 bytes overflow the 8 MiB stack
  after 87306, 7703 and 2029 calls, i.e. 96, 1089 and 4134 bytes a frame.
  `handwritten/heavy_stack.swift` (about 2.4 MiB of frames) agrees,
  `reject/heavy_frames.swift` (about 4.5 MiB) is rejected. The AST depth (at most
  3000) is checked iteratively before any recursive walk; a program so nested
  that the compiler itself refuses it is a build error, hence a rejection.
- **Program size**: the translation sets Lean's `maxRecDepth` before its
  definitions, and the frontend bounds what Lean's default heartbeats must
  elaborate (`swift2lhl.MAX_LIST`, `MAX_FUNC_NODES`, `MAX_NODES`, counted on the
  emitted terms; measured on the pinned Lean): a list (a block's statements, an
  array literal's elements) longer than 4000, a function of more than 40000 nodes
  (constructor applications) or a program of more than 400000 is a rejection.
  Lists of 10000 statements and 14000 literal elements were the largest that
  elaborated (11000 and 16000 ran out of heartbeats or recursion depth), one
  function of 66000 nodes did and of 88000 did not; 378000 nodes take 107 s
  alone (183 s on a loaded machine) against the driver's 300 s.
  `handwritten/large.swift` runs at the bounds (a 4000-element literal, a block of
  4000 statements, a function of about 39500 nodes);
  `reject/{long_block,long_array_literal,large_function}.swift` are one past.
  More than 200 functions are a
  rejection: the module's lookup theorems take time quadratic in their number
  (150, 250 and 400 trivial functions elaborate in 18, 46 and 115 s on a loaded
  machine, against the driver's 300 s); `handwritten/many_functions.swift` (200)
  agrees, `reject/too_many_functions.swift` (201) is rejected.
- **Array size**: arrays beyond `maxLen` = 2^20 elements are `RESOURCE` on the Lean
  side, dropped only against an oracle value or `TIMEOUT`.
- **Fuel**: 10^7 per case; `FUEL` is dropped only against an oracle `TIMEOUT`
  (30 s per case). A loop the pinned binary runs faster than that ends as a
  loud `diverge`: `for i in 5...n { s += i }` with `n = Int.max` traps in Swift
  (the sum overflows after about 4.3 * 10^9 iterations, in a few seconds) and
  is `FUEL` in Lean (DIVERGENCES.md 4).
- **Evaluation time and case size** (the drivers, not the frontend): the Lean
  interpreter appends to an array in time linear in its length, so a loop of
  `append`s is quadratic: 150000 appends agree, 250000 exceed the driver's 300 s
  (`lean-timeout`, an `error`). A case argument is a Lean literal elaborated
  after the module, outside its `maxRecDepth`: arrays of 6000 elements
  elaborate, of 10000 do not (an `error`). Both are loud; lifting the second
  needs the oracle plug-in (`hooks.py`, protected).
- **Tool failures**: a program the pinned toolchain does not build (an error, a
  compiler crash, no result within `TOOL_TIMEOUT` = 300 s, as for a type checker
  that explodes on nested tuples) is a rejection (`REJECT swiftc failed: ...`),
  as is a failure of `-dump-ast`, `swift-demangle` or `llvm-objdump`.
- **Crashes**: an oracle run that ends other than by exit 0 or SIGILL is
  `CRASH <how>`, a divergence against every Lean outcome.

## Gaps

Everything else is a rejection: other integer types, floating point, strings and
characters (beyond a literal message), bit and shift operators, `abs`, labeled
parameters (an unnamed `_: T` is accepted), defaults, `inout`, variadics, generics, closures, `throws`/`try`,
`switch`, `defer`, `do`, labels, `where`, `stride`, if/switch expressions,
optional chaining, nested optionals, optionals of arrays, labeled tuples, arrays
of arrays, dictionaries, sets, structs, classes, enums, protocols, extensions,
nested functions, globals, imports, other collection methods (`first`, `last`,
`removeLast`, `map`, ...), closed-range subscripts, `ArraySlice<Int>` parameters,
initializers other than `Array(s)` and `Optional(e)` (`Int()`, `Array<Int>()`,
`Array(repeating:count:)`). No generator or trusted suite yet
(the test/Interpreter selection of the pin is `corpora/` work for a later slice);
`Conformance/mutants.py` has six mutants.
