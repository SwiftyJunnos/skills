# Java divergences

Every disagreement between the Lean semantics and the pinned JDK found so far:
program, both outcomes, cause, fix.

## 1. A loop of 200 000 iterations ran out of fuel

- Program: `static long spin(long n) { long s = 0L; long i = 0L; while (i < n) { s += i; i++; } return s; }`,
  case `spin [200000]`.
- Outcomes: java `OK 19999900000`; Lean `FUEL`.
- Cause: the drivers' fuel (`hooks.FUEL`) was 10^5; each loop iteration costs fuel
  on the `while` recursion.
- Fix: `FUEL = 10^7` (a 2 000 000-iteration loop agrees); `FUEL` remains a
  divergence against any oracle outcome other than `TIMEOUT`.

## 2. A subList(1, 0) expectation in the unit tests

- Program: `new ArrayList<Long>().subList(1, 0)`.
- Outcomes: java `IllegalArgumentException`; the first unit test expected
  `IndexOutOfBoundsException`. The interpreter already agreed with the JDK.
- Cause: the test's expectation was written by hand, not taken from the JDK
  (`subListRangeCheck` tests `from < 0`, then `to > size`, then `from > to`).
- Fix: the test now carries the JDK's outcomes for (1, 0), (0, 1) and (-1, 5),
  printed by the pinned `java`.

## 3. A call chain with wide frames overflowed the JVM stack

- Program: 64 methods in a chain, each
  with 1000 live `long` locals (`max_locals` 2000 slots), case `f0 []`.
- Outcomes: java `EXC StackOverflowError`; Lean `OK 6336`.
- Cause: the frontend bounded only the number of methods in a call chain (64),
  not the size of their frames; its comment assumed an 8 MB thread stack, the
  pinned JVM's is 1 MB.
- Fix: the frontend reads each method's `max_stack`/`max_locals` from the class
  file and rejects a call chain needing more than a 256 KB budget (README,
  "Limits", with the measurements); programs that size are now also rejected by
  the program-size bound (50000 tree nodes). `reject/stack_frames.java` is a
  small chain rejected by the frame bound alone.

## 4. Deep or large programs crashed the frontend or failed in Lean

- Programs: a 700-deep `x + (x + ...)`, a 300-deep one, and 1600 locals in one
  method.
- Outcomes: java `OK ...`; frontend exit 1 (`RecursionError`) for the 700-deep one;
  Lean `maximum recursion depth has been reached` for the 300-deep one and the
  1600 locals.
- Cause: the translator walked the tree recursively without a bound; the oracle
  hook set `maxRecDepth` after the translated definitions, so it did not apply to
  them.
- Fix: `JavaDump.java` rejects nesting deeper than 1000 nodes right after parsing
  (and a javac `StackOverflowError` on deeper source), the frontend rejects methods
  over 12000 nodes and files over 50000 nodes or 128 methods, walks the tree
  iteratively, and the translation sets `maxRecDepth 100000` before its
  definitions. The 300-deep expression and the 1600 locals now agree, the 700-deep
  expression is rejected (nesting depth 1406).

## 5. A packaged source crashed the frontend's frame scan

- Program: `package sample; class Packaged {static long f(long x){return x;}}`, case `f [1]`.
- Outcomes: java compiles it (`sample/Packaged.class`); frontend exit 1
  (`NoSuchFileException .../Packaged.class`) instead of the rejection `packages`.
- Cause: the frame scan (divergence 3's fix) opened `<out>/<SimpleName>.class` and
  ran before the translator's package check.
- Fix: `JavaDump.java` rejects a package declaration right after parsing, and the
  frame scan finds class files by walking the output directory and matching their
  binary names; a class without its class file is a rejection (`frame sizes`),
  never an exception. `reject/packages.java` is the regression.

## 6. Non-ASCII method names: a Lean build failure, then an oracle error

- Programs: `static long \uD801\uDC00() { return 7L; } static long f() { return \uD801\uDC00(); }`
  (case `f []`), a method named U+10400 and a method named `λ` (cases on them).
- Outcomes: the frontend accepted them (exit 0). At first the generated
  module did not build (`lookup "\ud801\udc00" = some f0 := rfl`: "Not a
  definitional equality"); with that fixed, the Lean side ran, but the oracle failed
  (`oracle: no static method ??`): the name reaches `Oracle.java` mangled to `?`
  under the pinned C locale. Loud errors, never a silent disagreement.
  A record named U+10400 was already a javac
  rejection (`bad filename`, class-file generation in the C locale).
- Cause: identifiers outside ASCII were admitted, while the oracle's process
  boundary only carries ASCII.
- Fix: identifiers are ASCII only. `JavaDump.java` checks every name of the parse
  tree, as javac resolved it (Unicode escapes decoded), right after parsing, and
  rejects any other (`non-ASCII identifier U+XXXX (identifiers)`).
  `reject/non_ascii_name.java`, `reject/non_ascii_escape.java` and
  `reject/non_ascii_local.java` are the regressions; `handwritten/identifiers.java`
  (non-ASCII comments, `$`, `_`, an escape spelling an ASCII name) still agrees.
