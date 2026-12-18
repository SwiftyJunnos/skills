# Java

A first slice of Java: static methods over `long`/`int`/`boolean`, `Long` with
`null`, `List<Long>`/`ArrayList<Long>` and records, run in Lean and
agreeing with the pinned JDK. Anything outside the slice is rejected by the
frontend (exit 3, `REJECT <reason>`); nothing is translated silently.

## Parts

| Part | Where |
|---|---|
| Pin | `oracle.toml`: Temurin OpenJDK 25.0.4.1+1, `javac --release 25 -proc:none`, `java -ea -esa -XX:AutoBoxCacheMax=127`, a fixed environment |
| Semantics | `Semantics/{Value,Syntax,Interp}.lean` (namespace `Java`): its own interpreter, kernel-evaluable, structurally recursive on fuel |
| Frontend | `Frontend/java2lhl.py` on `Frontend/JavaDump.java` (javac's attributed tree, `com.sun.source.tree` + `Trees`), kind table `Frontend/kinds.py` |
| Oracle | `Conformance/oracle/{hooks.py,Oracle.java}`: compiles the program with the pinned javac, runs each case in its own JVM |
| Harness | `tools/Harness/Java.lean`: renders outcomes as `Oracle.java` does |
| Tests | `Tests/Interp.lean`: `#guard`s and a `decide +kernel` run |
| Corpus | `Conformance/handwritten/*.java` (cases on `// lhl-case:` lines), `Conformance/reject/*.java` |

Run: `ci/check.sh Java` (needs the pinned JDK at `$LEANSEM_JDK`, default: the JDK
of `java` on PATH).

## Outcomes

`OK <value>` with `long`/`int`/`Long` values in decimal, `true`/`false`, `null`,
lists `[a,b]`, records `Name(a,b)`; `EXC <simple class name>` for an exception
escaping the call. Case arguments are JSON, converted by the called method's
parameter types (a JSON array becomes a fresh `ArrayList<Long>`).

## The slice

Types `int`, `long`, `boolean`, `Long`, `List<Long>`/`ArrayList<Long>`, records of
the file. Static methods of one top-level class; locals; `if`, `while`, `for`,
`break`, `continue`, `return`; `+ - < <= > >= == != ! && || ?:`, unary `-`, `+= -=
++ --` as statements; `Math.min`; `new ArrayList<>()`, `new ArrayList<>(c)`; list
`size get set add addAll subList isEmpty`; record construction and accessors;
`throw new C(...)` for unchecked `java.lang` exceptions. `Frontend/FEATURES.md`
classifies all 117 `Tree.Kind`s.

Value model: references with identity on a heap; `ArrayList` with its `modCount`;
`subList` a view (root, parent, offset, size, expected `modCount`) after the JDK
source, so writes through a view reach the backing list, structural changes through
a view update every ancestor view, and any other structural change of the root
invalidates the view (`ConcurrentModificationException` at its next use, in the
JDK's check order). A result holding an invalidated view is
`UNRENDERABLE ConcurrentModificationException` on both sides.

## Fits Core/?

No: Core (the C++/Rust interpreter) models C-style objects, lvalues and UB;
Java needs references to heap objects with identity, `null`, boxing, a
library-defined view type and exceptions as outcomes, without UB. As Python and
JavaScript do, Java has its own small interpreter.

## Limits

- **Integers**: `int` 32-bit and `long` 64-bit two's-complement, wrapping exactly
  (`wrap32`, `wrap64`); `(int)` of a `long` keeps the low 32 bits. Literals are
  decimal only and range-checked on their raw text.
- **Recursion and stack depth**: rejected statically, so no program reaches the
  JVM's stack limit (`StackOverflowError` is not modelled). Rejected: recursion (a
  cycle in the call graph), call chains deeper than 64 methods, and call chains
  whose frames exceed a stack budget of 256 KB. A frame counts
  `8 * (max_stack + max_locals) + 256` bytes, read from the method's class file
  (javac's `Code` attribute, through `JavaDump.java`). Measured on the pinned JVM
  with the oracle's flags (`-ea -esa`, default `-Xss`: `ThreadStackSize` 1024 KB):
  a self-recursive method of `slots = max_stack + max_locals` overflowed after `n`
  frames with `n * (8 * slots + 256)` between 883 KB (4006 slots, 28 frames) and
  990 KB for frames of 300 slots and more, and above 1 MB for smaller frames (the
  estimate over-counts them; 25 shapes from 6 to 4006 slots); a chain of methods
  with 6736-slot frames overflowed at 18 methods (975 KB by the estimate), 16 ran.
  The budget is a quarter of the thread stack (3.4x below the smallest measured
  overflow), leaving the rest to the oracle's reflective call, library code and
  class loading.
  `reject/stack_frames.java` (6 such methods and a leaf, 325 KB) is rejected,
  `handwritten/limits.java` (4 methods and a leaf, 204 KB) runs on both sides.
- **Program size**: rejected beyond measured bounds, so every accepted program
  translates and elaborates in Lean: nesting deeper than 1000 tree nodes
  (`JavaDump.java` checks right after parsing; javac's own parser overflows its
  stack near 2800 levels of nested `+`, also a rejection), a method of more than
  12000 tree nodes (one Lean definition: 20000 hits the default heartbeat limit),
  more than 50000 nodes or more than 128 methods in a file (the `lookup` theorems
  grow quadratically: 300 methods take 64 s). The translation sets
  `maxRecDepth 100000` for its definitions (a 300-deep expression exceeds Lean's
  default). Measured: a 1000-deep expression elaborates in 1.5 s, 4 methods of
  12000 nodes plus 120 empty ones in 26 s.
- **List size**: lists beyond `maxListLen` = 2^20 elements are `RESOURCE` on the
  Lean side, dropped only against an oracle value, `OutOfMemoryError` or timeout.
- **Fuel**: 10^7 per case; `FUEL` is dropped only against an oracle `TIMEOUT`
  (30 s per case).
- **Box identity**: `==`/`!=` between two `Long`s is rejected (its result depends
  on the box cache); `Integer`, `Boolean` and other boxes are outside the slice.

## Gaps

Everything else is a rejection: strings, `char`, floating point, `*`, `/`, `%`,
bitwise and shift operators, arrays, `Integer` and other boxes, classes other than
records, instance methods, fields, interfaces, enums, generics beyond `List<Long>`,
lambdas, `switch`, `try`/`catch`, enhanced `for`, `do`-`while`, labels, other list
methods (`remove`, iterators, `equals`, `toString`, `List.of`), record methods
other than accessors, checked exceptions, non-ASCII identifiers (the oracle
runs in the C locale and cannot name a non-ASCII method; comments may hold any
text). No generator, mutants or trusted suite
yet (the jtreg selection of the pin is `corpora/` work for a later slice).
