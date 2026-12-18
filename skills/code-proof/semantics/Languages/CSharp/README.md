# C#

A first slice: `int` and `long` (32- and
64-bit, wrapping: the unchecked context), `bool`, `int?` and `long?` with the
lifted operators, `List<long>` (a reference type) with `Count`, the indexer,
`GetRange` (a copy), `Add`, `AddRange` and element stores, value tuples with
deconstruction; `Math.Min`/`Math.Max`; `+ - *`, comparisons, `&& || !`, `?:`,
`??`; `if`/`else`, `while`, `do`, `for`, `break`, `continue`; static methods and
calls; `throw new C("...")` and the runtime's exceptions as outcomes.
Everything else is a frontend rejection with a reason (`Frontend/FEATURES.md`).

| Part | Content |
|---|---|
| `Semantics/` | values (`Value`: integers, bools, null, list references, tuples; the heap), syntax (`Syntax`), interpreter (`Interp`) |
| `Tests/` | unit tests against the pinned .NET's results, with `decide +kernel` evaluations |
| `Frontend/` | `cs2lhl.py` (the driver) and `cs2lhl/` (the analyser, C# on the pinned SDK's own Roslyn: compile first, then the semantic model's IOperation trees; its table `Table.cs`); `cstool.py` (the pinned toolchain); `FEATURES.md` |
| `Conformance/` | `oracle/` (`hooks.py`, `oracle.py`, the harness `Harness/Harness.cs`), `handwritten/`, `reject/`, `features_test.py` |
| `oracle.toml` | .NET SDK 10.0.401 (C# 14), runtime 10.0.12, linux-x64, nullable enabled, Debug, unchecked, the reference pack, the oracle's environment |

## Why the interpreter is not `Core/`

`Core/` is the C++ slice's interpreter (`skills/antony/references/new-language.md`, "Does the
language fit Core/?"). C# differs in what every rule touches:

- **Integers.** C#'s `int`/`long` wrap in the default unchecked context; in
  `Core` a signed overflow is undefined behaviour.
- **Outcomes.** C# has no undefined behaviour in the slice; an out-of-range
  index, a bad `GetRange`, `.Value` of null are exceptions with runtime class
  names, an outcome class of their own.
- **Values.** `List<long>` is a garbage-collected reference type (aliasing is
  the heap's), `int?` is a value type with lifted operators and null, value
  tuples are copied by value but keep list references. `Core.Val` has none of
  these.

So `Semantics/` is its own interpreter, built the same way as Python's
(executable, structurally recursive on fuel, a heap of lists; a refutation is a
computation).

## Value model

- A list is an object on the heap (`St.heap`); a `List<long>` value is
  `.ref a`. An assignment, an argument, a tuple element copies the reference:
  aliases see each other's writes (`handwritten/lists.cs`: `Alias`,
  `Mutated`, `TupleAlias`). `GetRange` allocates a new list with a copy of the
  elements (`CopyIsIndependent`). `AddRange` reads its source before writing, so
  `xs.AddRange(xs)` doubles `xs`. `==`/`!=` on lists is reference equality.
- Lists are never null in the slice: no accepted expression produces a null
  reference (a `null` of a reference type is rejected; the compile step rejects
  every nullable-reference warning, CS8600-CS8799 except CS8629). So the
  `NullReferenceException` paths of the runtime are unreachable.
- `int?`/`long?`: a value or `.null`. Lifted `+ - *` and unary `-` give null
  if an operand is null, `< <= > >=` give false, `==`/`!=` compare nullness
  first (spec §12.4.8). `.Value` and `(T)n` of null throw
  `InvalidOperationException` (CS8629 is admitted: this is modelled).
- Value tuples (at most 7 elements; `ValueTuple`'s `TRest` nesting is outside
  the slice) are values; a copy is a copy, a list inside stays a reference.
- Static types come from the compiler: `int` and `long` values are both
  `.int z`; every operation carries the width the semantic model gives it
  (`.bin .i32 .add` wraps at 32 bits). Implicit conversions are explicit in
  the IOperation tree; the analyser emits a `conv` for the two that change a
  value (unchecked narrowing `(int)` of a `long`, unwrapping a nullable) and
  nothing for the others (widening, wrapping into a nullable, target-typed
  conditionals and tuple literals), and rejects every other conversion.

## Evaluation order

Strictly left to right: operands before the operator, the receiver before the
arguments, every argument before the call, the index and value of an element
store before its bounds check (C# spec §12.4.1, §12.6.2.2, §12.21.2). Unlike Go
and C++, C# fixes this order and the compiler and JIT keep it;
`handwritten/order.cs` checks it where it is observable (which exception wins,
the order of side effects through a list).

Side effects are confined to statements: assignments, `++`/`--`, `Add`,
`AddRange` and element stores are admitted only as expression statements, never
as values. Calls of the program's methods may appear in expressions (their
effects on lists happen in order: `handwritten/order.cs`, `Grows`).

## Limits

- **Integers**: `int` is 32 bits, `long` 64, two's complement, wrapping on
  `+ - *`, unary `-`, `++`, `--` and compound assignment (`CSharp.wrap`,
  `Int.bmod`), exact; `(int)` of a `long` keeps the low 32 bits. Checked
  contexts (`checked(...)`, `checked { }`, and `unchecked` too) are rejected;
  the project setting is unchecked (`oracle.toml`: `-checked-`). Constant
  expressions are folded by the compiler with C#'s rules (an overflowing one is
  error CS0220: a rejection). Other integer types (`uint`, `ulong`, `short`,
  `byte`, ...), floating point and `decimal` are rejected; so is an unsuffixed
  literal from 2147483648 to 4294967295, which is a `uint`.
- **Literals**: checked on the raw token: decimal digits (with `_`) and an
  optional `L`; hexadecimal, binary, real, unsigned and lower-case `l` literals
  are rejected. Case arguments outside `long`'s range are refused by the hooks
  before either side runs; outside an `int` parameter's range they are refused
  by both the harness and `CSharp.run` (an error, never an outcome).
- **Identifiers**: ASCII letters, digits and `_` on the raw token (a verbatim
  `@` prefix allowed: `handwritten/names.cs` has `@class`). Non-ASCII letters,
  `\uXXXX` escapes and formatting characters such as U+200B (which Roslyn drops
  from the name, so `F\u200Boo` is `Foo`) are rejected (`reject/ident_*.cs`):
  a method's name reaches the oracle's reflection lookup, the Lean lookup lemmas
  and the case lines, and only ASCII names are checked to agree on all three.
  The oracle finds the class and its methods by reflection over the compiled
  assembly, never by matching the source text.
- **Recursion and stack depth**: recursion (any cycle in the call graph) is
  rejected, and so is any call chain longer than 64 methods
  (`Analyser.MaxCallDepth`; `handwritten/chain.cs` at the bound). A .NET stack
  overflow kills the process (not catchable); 64 frames of slice methods on the
  harness's 64 MiB thread stack cannot overflow it.
- **Program size**: at most 64 methods (`Analyser.MaxMethods`: the emitted
  `rfl` lookup lemmas cost quadratic time in the method count, 100 methods 9 s,
  200 methods 32 s, measured), syntax nested at most 200 deep, at most 20000
  syntax nodes, method names of at most 32 characters (the lookup lemmas
  compare names in the kernel: 64 methods with names sharing a prefix take
  15 s at 16 characters, 27 s at 32, 56 s at 64, and 1000-character names
  exceed the drivers' 300 s, found by testing) (`reject/deep_nesting.cs`,
  `reject/many_methods.cs`, `reject/long_name.cs`). The worst case at every
  bound at once (`handwritten/bounds.cs`: a 64-method chain, 32-character
  names, each body nested 97 deep) translates and evaluates in about 35 s. `set_option maxRecDepth` is raised
  before the translated definitions, so every accepted program elaborates.
- **Tuple size**: every value tuple type has at most 64 scalar fields
  (`Analyser.MaxTupleLeaves`). A value tuple is a struct; the pinned JIT
  throws `InvalidProgramException` for one nested 14 levels deep in pairs of
  `long` (16384 fields, 128 KiB) and runs 13 levels (measured, found by
  testing: Lean computed a value there). `reject/tuple_size*.cs`;
  `handwritten/tuples.cs` (`Largest`) at the bound.
- **List length**: the interpreter builds lists up to `seqLimit` (2^24)
  elements; beyond, `RESOURCE`, discarded against a value or an
  `OutOfMemoryException` (the oracle's GC heap is capped at 4 GiB,
  `DOTNET_GCHeapHardLimit`).
- **Non-termination and long loops**: Lean `FUEL` against the oracle's
  `TIMEOUT` (10 s per case) is discarded. The harness fuel is 100000 (as for
  Python and Go): a loop that terminates after more steps than that is a loud
  divergence (Lean `FUEL`, .NET `OK`), never a wrong agreement.

## The oracle's harness

`Conformance/oracle/Harness/Harness.cs` is its own assembly, compiled apart
from the program: the program is compiled by the pinned `csc` with the pinned
flags into a library, the harness loads it and calls the named static method by
reflection, on a thread with a 64 MiB stack. Nothing the program declares can
shadow what the harness uses, and the frontend admits no static fields, static
constructors, module initializers or attributes, so the call is the only user
code that runs. Only the call is inside the harness's `try`; an exception while
rendering is a harness error (exit 2, an `error` in the drivers), never an
outcome. The analyser compiles in memory with the same settings (Roslyn
`CSharpCompilationOptions`: `NullableContextOptions.Enable`,
`OptimizationLevel.Debug`, `checkOverflow: false`, the reference pack's
assemblies) before it translates.

## Outcomes

One line per case, in the format of `tools/README.md`:

- `OK v`: `int`/`long` in decimal, `bool` as `True`/`False`, a null
  `int?`/`long?` as `None`, `List<long>` as `[a,b]`, a value tuple as
  `(a,b)`, `void` as `()`.
- `EXC <class>`: the runtime class of the exception that escaped the call
  (`e.GetType().Name`): `ArgumentException`, `ArgumentOutOfRangeException`,
  `InvalidOperationException`, `Exception`, `OutOfMemoryException`.
- `FATAL <message>` from the oracle when the process dies without an outcome.

Case arguments are JSON values read at the called method's parameter types:
integers for `int`/`long`, `true`/`false` for `bool`, an integer or `null` for
`int?`/`long?`, an array of integers for `List<long>` (a new list each).

## Oracle

`oracle.toml` pins the .NET SDK 10.0.401 (tarball sha512 checked in CI),
runtime 10.0.12, C# 14, linux-x64, and the compiler flags `-langversion:14
-nullable:enable -optimize- -checked- -deterministic -noconfig -nostdlib`
against the `Microsoft.NETCore.App.Ref` 10.0.12 reference pack, and the whole
environment (`DOTNET_ROOT` the toolchain, a 4 GiB GC heap limit, workstation
GC, invariant globalization, no tiered PGO). `$LEANSEM_DOTNET` names the
`dotnet` host; a toolchain with any other SDK or runtime is an error.

## Gaps

Not in this slice (each rejected by the frontend): division and remainder,
bitwise and shift operators, checked contexts, other numeric types, strings,
chars, arrays, other collections and `List<T>` element types, most `List`
methods (`Insert`, `Remove`, `Contains`, `Clear`, ...), `foreach`, `switch` and
patterns, `try`/`catch`/`finally`, lambdas and local functions, classes,
structs, records, fields and properties, generics, `ref`/`out`/`in`, named
arguments and default values, LINQ, `async`, `null` references, recursion.
Not yet built: a generator, mutants beyond two (`Conformance/mutants.py`), the trusted suite (Roslyn
`Emit`/`Emit2`/`Emit3` and runtime `List<T>` tests), proofs (Sym, Mono).
