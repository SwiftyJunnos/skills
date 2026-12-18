# Divergences

None open: every handwritten program agrees with the pinned .NET, every
rejection program is rejected for its reason.

## Closed

| Program | .NET | Lean | Cause | Fix |
|---|---|---|---|---|
| 64 methods with 1000-character names (found by testing) | `OK 17` | Lean timeout (300 s): an `error`, loud | the `rfl` lookup lemmas compare names in the kernel, linear in the shared prefix | names of at most 32 characters (`Analyser.MaxNameLength`), `reject/long_name.cs`; `handwritten/bounds.cs` at every bound: 35 s |
| `var t1 = (a, a); var t2 = (t1, t1); ...; var t14 = (t13, t13);` (`reject/tuple_size_nested.cs`; found by testing) | `EXC InvalidProgramException` (JIT: a 128 KiB struct local) | `OK 1` | value tuples modelled without a size limit | tuple types limited to 64 scalar fields (`Analyser.MaxTupleLeaves`); frontend rejection |
| `var (x, (y, z)) = (a, (b, a - b));` (found by mutation fuzzing) | compiles and runs | `REJECT deconstruction: only into locals, parameters and discards`, though the row for `ParenthesizedVariableDesignation` admits deconstruction into locals | a nested tuple target was not a local | a nested target receives its element in a fresh temporary, then is deconstructed in turn (after the enclosing level, as C# assigns); `handwritten/nested_deconstruction.cs` (8 cases); two mutants in `Conformance/mutants.py` |

## Behaviours of the pinned toolchain that decided rules (measured with SDK
10.0.401 / runtime 10.0.12, unchecked):

| Program | .NET | Decision |
|---|---|---|
| `long.MaxValue + 1` (constant) | compile error CS0220, even unchecked | constants folded by the compiler; compile first rejects |
| `long w = xs.Count + int.MaxValue` | -2147483647 (the `int` sum wraps before widening) | widths from the semantic model per operation |
| `(int)(1L << 32)` | 0 | `conv` narrow = low 32 bits (`wrap .i32`) |
| `xs.GetRange(2, 2)` on 3 elements | `ArgumentException`; `(-1, 1)`: `ArgumentOutOfRangeException` | `CSharp.getRange` checks in List.cs order |
| `xs[3]`, `xs[3] = v` on 3 elements | `ArgumentOutOfRangeException` | `getAt`, `setIndex` |
| `long? n = null; n.Value` | `InvalidOperationException` | `convert` unwrap |
| `xs.AddRange(xs)` on `[4,5]` | `[4,5,4,5]` | source read before the write |
| `new List<long>() == new List<long>()` | `False` | reference equality |
| `4294967295` as a `long` initializer | the literal is a `uint` | every part of a constant must be of a slice type |
| `while (i < 200000) i++` | `OK` | beyond the harness fuel: Lean `FUEL`, a loud divergence (README, Limits) |
