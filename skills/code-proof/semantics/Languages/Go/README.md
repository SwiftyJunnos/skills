# Go

A first slice: wrapping `int`, `bool`,
`[]int` with `len`, indexing, two-index slicing and `append`; `min`; `+ - *`,
comparisons, `&& || !`; `if`/`else`, the three `for` forms, `break`,
`continue`; multiple results and tuple assignment; calls; `panic` as an outcome.
Everything else is a frontend rejection with a reason (`Frontend/FEATURES.md`).

| Part | Content |
|---|---|
| `Semantics/` | values (`Value`: `int`, `bool`, `[]int` as trees), syntax (`Syntax`), interpreter (`Interp`) |
| `Tests/` | unit tests against go1.27.2's results, with `decide +kernel` evaluations |
| `Frontend/` | `gotolhl.py` (compile first: `go vet` and a gc build; then the analyser) and `gotolhl/` (the analyser on `go/parser` + `go/types`, its table `table.go`); `gotool.py` (the pinned toolchain); `FEATURES.md` |
| `Conformance/` | `oracle/` (`hooks.py`, `oracle.py`, the harness `lhlmain.go`), `handwritten/`, `reject/`, `features_test.py` |
| `oracle.toml` | gc 1.27.2, linux/amd64, language version 1.27, the oracle's environment |

## Why the interpreter is not `Core/`

`Core/` is the C++ slice's interpreter. Go differs in what every rule touches:

- **Integers.** Go's `int` wraps (spec, "Integer overflow"); in `Core` a signed
  overflow is undefined behaviour.
- **Outcomes.** Go has no undefined behaviour in the slice; out-of-range
  indexing and slicing are run-time panics, an outcome class of their own.
- **Slices.** A Go slice is a view of a backing array with a capacity;
  reslicing up to the capacity exposes elements beyond the length, and `append`
  writes into the array when it fits. `Core.Val` has no such value.

So `Semantics/` is its own interpreter, built the same way as Python's
(executable, structurally recursive on fuel; a refutation is a computation).

## Aliasing

Values are immutable trees: a slice is its elements plus the known part of
its backing array beyond its length (`Val.slice xs spare exact`). This is exact
because nothing in the slice can observe a write through a shared array:

- slice elements are never assigned (`s[i] = v` is rejected);
- `append` is admitted only as `x = append(x, ...)` (or `append(x, t...)`) on a
  local `x` that owns its array: every value assigned to `x` is its zero value,
  `nil`, a composite literal or its own `append`, and `x` is otherwise used only
  in `len(x)`, `x[i]`, as `t` in `append(y, x...)` or returned. Parameters never
  own their array (the caller may share it). So no second slice ever shares an
  owned array, and an append that writes into spare capacity changes nothing
  another value can see.

The capacity after an `append` that reallocates is the compiler's choice, not
the runtime's growth rule alone: escape analysis gives a small non-escaping
backing array a 32-byte stack buffer (measured at go1.27.2: `append(nil, 1)`
has capacity 4 in a non-escaping slice, 1 in an escaping one). So after such an
append the capacity is unknown (`exact = false`), `cap` is rejected, and an
operation whose outcome would depend on it (reslicing beyond the known part)
is `stuck`, a divergence, never a guess. The ownership rule never lets an owned
slice be resliced, so this is unreachable in accepted programs.

## Evaluation order

The Go spec fixes the order of calls and of `&&`/`||` only. gc evaluates every
call of an expression before its index and slice operations (measured:
`a[i] + g()` panics in `g`, not with the index panic), and index and slice
operations not in source order either (`len(a[2:i]) + a[i]` panics in the
slice). The interpreter evaluates left to right; the analyser rejects every
expression with two or more operands (of one operator, call or literal) that
contain calls, index or slice operations of more than one kind. With one kind,
any order gives the same outcome (one panic kind; calls are ordered by the spec).

## Limits

- **Integers**: `int` is 64 bits (pinned target linux/amd64), two's complement,
  wrapping on `+ - *` and unary `-`: `Go.wrap` (`Int.bmod` by 2^64), exact.
  Other integer types are rejected. Constants are folded by `go/types` with
  arbitrary precision, as the compiler does; an overflowing constant is a
  compile error, so a rejection.
- **Recursion and stack depth**: recursion (any cycle in the call graph) is
  rejected, and so is any acyclic call chain longer than 64 functions
  (`maxCallDepth` in `Frontend/gotolhl/trans.go`; `reject/deep_chain.go`,
  `handwritten/chain.go` at the bound). Go's stack grows to 1 GB and its
  overflow is a fatal error, not a recoverable panic; 64 frames of slice
  functions are far below it, so neither side can run out of stack.
- **Literals**: checked on the raw token: integer literals (any base, with
  `_`) only; a float, imaginary or rune literal is rejected even when its value
  is an integer (`2.0`, `1e3`, `'a'`). Constant expressions are folded exactly
  by `go/types`; a constant outside `int`'s range is a compile error, and the
  frontend checks the range again where it emits the value. Case arguments
  outside `int`'s range are refused by the hooks before either side runs.
- **Slice length**: the interpreter builds slices up to `seqLimit` (2^24)
  elements; beyond, `RESOURCE`, discarded against a value or a fatal error
  (out of memory under the oracle's 4 GB address-space cap).
- **Program size**: rejected beyond measured bounds, so every accepted program
  translates, elaborates and runs well inside the drivers' 300 s
  (`Frontend/gotolhl/main.go`, `sizeBounds`, checked with an explicit stack
  before anything else walks the tree; `maxLocals` in `trans.go`): syntax
  nested deeper than 1000 nodes, a function of more than 12000 syntax nodes
  (one Lean definition: 7000 statements, about 56000 nodes, exceed Lean's
  default heartbeats), more than 50000 nodes in the file, more than 64
  functions or a function name longer than 32 characters (the module's `rfl`
  lookup theorems compare each name with every earlier one: 101 functions take
  9 s, 201 31 s, 501 177 s; 101 functions with 32-character names sharing a
  prefix 69 s, with 1000-character names over 600 s), more than 128 variables
  in a function (parameters, results and locals: a step costs time linear in
  the frame; an endless loop beside 1300 locals takes 205 s to spend 10^7
  steps), and `for` loops nested deeper than 8 (the iterations multiply: 30
  nested two-iteration loops run 2^30 times). The translation sets
  `maxRecDepth 100000` before its definitions (a 250-term sum exceeds Lean's
  default 512). `handwritten/limits.go` runs at the bounds (an expression 994
  nodes deep, 1400 statements, 128 variables, 8 nested loops); the worst case
  at every bound at once (4 chained functions of about 11800 nodes, 64
  functions with 32-character names) elaborates and runs in 38 s;
  `reject/size_*.go` are one past each bound.
- **Fuel**: a step budget for the whole run, 2 x 10^6 steps per case
  (`hooks.FUEL`; `Semantics/Interp.lean`, `tick`/`charge`): every expression,
  statement, list element and call costs a step, and slice operations one more
  per 64 elements they traverse or copy, so the work of a run is bounded
  however its loops and calls nest. A simple counting loop runs about 100000
  iterations within it (`handwritten/limits.go`, `count [100000]`); an endless
  loop spends it in about 3 s. Lean `FUEL` against the oracle's `TIMEOUT`
  (10 s per case) is discarded. A loop that terminates after more steps than
  the budget gives Lean `FUEL` against gc's `OK`: a loud divergence the gate
  reports (as in Python and JavaScript), never a wrong agreement. Any other
  undecided pair is a divergence.

## The oracle's harness

`Conformance/oracle/lhlmain.go` is compiled into the program's package, so the
program could shadow what it uses: its imports are aliased (`lhlfmt`,
`lhlreflect`, ...) and its declarations named `lhl...`, and the frontend
rejects a top-level function with the `lhl` prefix, one named like a
predeclared identifier (it would replace `len` for the whole package), and
every other package-level declaration. Locals named like builtins stay local
(`handwritten/names.go`).

Conversions (`int(x)`, `[]int(nil)`) and implicit conversions other than of
constants and `nil` do not exist in the slice: the frontend rejects them; no
value outside `int`, `bool`, `[]int` reaches the interpreter, so its `stuck`
type checks are unreachable in accepted programs.

## Outcomes

One line per case, in the format of `tools/README.md`:

- `OK v` for one result, `OK (v1,...,vn)` for several; `int` in decimal,
  `bool` as `True`/`False`, `[]int` as `[a,b]` (a nil slice is `[]`).
- `EXC panic:index` (run-time error "index out of range"), `EXC panic:slice`
  ("slice bounds out of range"), `EXC panic:explicit` (`panic(c)`; the value
  is not compared). Any other run-time error prints `EXC panic:runtime:<message>`
  on the oracle side, which the interpreter never produces: a divergence.
- `FATAL <message>` from the oracle when the process dies without an outcome.

Case arguments are JSON values read at the called function's parameter types:
integers for `int`, `true`/`false` for `bool`, arrays of integers for `[]int`
(a new slice, capacity = length, as `Go.ints`).

## Oracle

`oracle.toml` pins gc go1.27.2 linux/amd64 (the official tarball, sha256
checked in CI), language version 1.27 in the program's `go.mod`, and the whole
environment (`GOTOOLCHAIN=local`, `GOFLAGS=`, `GOENV=off`, `GOWORK=off`,
`CGO_ENABLED=0`, `GOAMD64=v1`, `GOMAXPROCS=1`, no `GODEBUG`). `$LEANSEM_GO`
names the `go` binary; any other version is an error. The program is compiled
once with `lhlmain.go` (calls the named function through `reflect`, recovers its
panic) and each case runs in its own process. The functions it can call are
listed by `oracle/lhlfuncs/` with the pinned toolchain's `go/parser`, not read
from the text: any layout gc accepts works, and a comment or a string is never
taken for a declaration (`handwritten/layout.go`).

## Gaps

Not in this slice (each rejected by the frontend): strings, other integer
types, division, shifts, bitwise operators, maps, structs, pointers, methods,
interfaces, closures, `range`, `switch`, labels, `defer`/`recover`,
goroutines and channels, generics, element assignment, `copy`, `cap`, `make`,
`max`, recursion, imports, identifiers outside `[A-Za-z_][A-Za-z0-9_]*`
(Go allows Unicode letters and digits; the harness and the emitted Lean names
are ASCII-only). Not yet built: a generator, mutants beyond the fuel budget's two (`Conformance/mutants.py`), the trusted
suite (`test/*.go` run tests at go1.27.2), proofs (Sym, Mono).
