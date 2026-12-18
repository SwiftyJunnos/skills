# Go divergences

One entry per divergence found by any corpus: program, both outputs, cause, fix.
Newest last. No semantic divergence so far: every handwritten case agreed
with gc go1.27.2. Three harness errors (no wrong agreement, the driver failed
loudly):

- **Oracle function discovery** (found by review, probes in the layout of
  `handwritten/layout.go`). Program: an accepted declaration indented,
  split across lines (`func` / `f() int {...}`), the second of two on one line,
  or `func absent() int {...}` inside a block comment. Lean: `OK 7` etc. Oracle:
  `panic: lhl: no function f` (the name was missing from the call table) or the
  build error `undefined: absent`; langdriver verdict `error`. Cause:
  `oracle.py` found functions with the regex `^func NAME(`. Fix: the helper
  `oracle/lhlfuncs/` lists top-level functions with `go/parser`;
  `handwritten/layout.go` agrees (6 cases).
- **Non-ASCII identifiers** (found by review, probes
  `func écho() int` and `func 𐐀() int{...};func f() int{return 𐐀()}`). Lean:
  the frontend accepted both. Oracle: for `𐐀`, the build error of an invalid
  surrogate escape in the call table (`oracle.py` wrote the Go map key with
  `json.dumps`), and the emitted Lean lookup theorem did not compile either; for
  `écho`, case generation raised `ValueError` (`hooks.py` takes case names to be
  `[A-Za-z_]...`). Verdict `error`. Cause: Go identifiers may be Unicode
  letters and digits; the harness and the Lean emitter assume ASCII. Fix: the
  frontend rejects every identifier outside `[A-Za-z_][A-Za-z0-9_]*` ("non-ASCII
  identifier", `reject/unicode_*.go`); a gap in README.

- **Program size and fuel** (found by testing). Programs: a
  250-term `x+x+...`, 300-term subtractions, products and comparisons, 100
  nested `if`s, 2000 statements; 1001 functions; 30 nested two-iteration loops;
  a finite loop of 99990 steps. Outcomes: gc `OK ...`; Lean `maximum recursion
  depth has been reached` (the first six), `lean-timeout` after 300 s (1001
  functions, 30 nested loops), `FUEL` against `OK 99990`. Verdicts `error` and `diverge`. Causes: the hooks set
  `maxRecDepth` after the translated definitions, so it did not apply to them;
  the module's lookup theorems are quadratic in the function count; fuel only
  bounded the recursion depth, so `k` nested loops could run `fuel^k`
  iterations before `FUEL` (30 nested loops: 2^30 iterations inside the
  fuel), and a simple loop of more than 100000 steps was `FUEL`. Fix: the
  translation sets `maxRecDepth 100000` before its definitions; the analyser
  rejects programs beyond measured size bounds (nesting, nodes per function
  and file, functions, name length, variables, loop nesting: README "Limits",
  `reject/size_*.go`); fuel is a step budget for the whole run (2 x 10^6,
  slice operations charged per 64 elements), so every accepted program ends
  within seconds. The six now agree, the 1001 functions and the 30 nested
  loops are rejected, the 99990-step loop agrees; a loop beyond the budget is still a
  loud `FUEL` against gc's value (README). Mutants `fuel-per-depth` and
  `chunk-1` (`Conformance/mutants.py`) are killed by `handwritten/limits.go`.

Behaviours of gc found while building the slice that decided a rule (not
divergences; the frontend rejects what would expose them):

- **Capacity after append** is not the runtime's growth rule alone:
  `var s []int; s = append(s, 1)` has `cap(s) == 4` when `s` does not escape
  (a 32-byte stack buffer) and 1 when it does. The semantics leaves the capacity
  after a reallocating append unknown; `cap` is rejected (`reject/cap_builtin.go`).
- **Order of panics**: `a[i] + g()` panics in `g` before the out-of-range index;
  `len(a[2:i]) + a[i]` panics in the slice expression first; `h(a[i], g())`
  panics in `g`. The frontend rejects operands that mix calls, index and slice
  operations (`reject/evalorder_*.go`).
- **Recursion depth**: a stack overflow is a fatal error at 1 GB of stack, not a
  panic, and depends on frame sizes: recursion is rejected (`reject/recursion.go`,
  `reject/mutual_recursion.go`).
