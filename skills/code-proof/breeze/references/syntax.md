# The while language: permissible encoding constructs

The sequential language is the open-source `LHL` (namespace `LHL`). All constructs described below occur in compiled files: `examples/*/Verify.lean` and `references/Idioms.lean`. Copy from those files rather than writing from memory.

## Imports and opens

```lean
import LHL.Notation                  -- V / G / A, ::=, CALL, RETURN, σ.lv / σ.gv / σ.arr
import LHL.WfCheck                   -- checkProgram (the well-formedness check)
import LHL.Interp.Sound              -- refutations: the reference interpreter run
import LHL.WP.WPHelpers              -- proofs: WpD and the wp_* tactics
import LHL.WP.WPSoundAndComplete     -- proofs: holds_of_specs
import LHL.Interp.Entry              -- mkEntry, vals, arrs, runMain, not_holds_of_runMain*

namespace <Something>

open LHL LHL.Interp                  -- refutations (`examples/sum-c`)
-- open LHL LHL.WP LHL.Interp       -- proofs (`examples/max3-python`)
```

Import only what the run needs: a refutation needs neither `LHL.WP.*` module, a proof does not need `LHL.Interp.Sound`. Under the sequential semantics (`wp`) the checker accepts exactly these modules: `LHL.Core`, `LHL.Wf`, `LHL.WfCheck`, `LHL.Notation`, `LHL.Interp.Sound`, `LHL.Interp.Complete`, `LHL.Interp.Fast`, `LHL.Interp.Program`, `LHL.Interp.Entry`, `LHL.Lib.Data`, `LHL.Lib.Eval`, `LHL.Logic.Tables`, `LHL.Logic.Contracts`, `LHL.WP.WP`, `LHL.WP.WPHelpers`, `LHL.WP.WPSoundAndComplete`. Place imports ahead of the sole namespace declaration; sharing a namespace prefix does not count as an import allowlist. `mkEntry`, `vals`, `runMain` and the `not_holds_of_runMain*` lemmas live in `namespace LHL.Interp` (`LHL/Interp/Entry.lean`), so the examples call them unqualified after `open LHL.Interp`; otherwise write `LHL.Interp.mkEntry`.

## Values and state

- Scalars are all unbounded `Int` values; booleans, floats, and strings do not exist. Boolean values are represented as `0`/`1`, while any other kind of value is either encoded or havoced (`translation.md`).
- Three separate stores, each with its own name sort: **locals** (`Var`: parameters and locals of the running procedure), **global scalars** (`GVar`), and **global arrays** (`GAVar`). The notation says which store a name targets: `V "x"` reads a local, `G "n"` a global scalar, `A "a" i` an array element. A local never shadows or collides with a global.
- `State` is `⟨glob, loc⟩`: `glob : GlobalState` holds `vars : GVar → Int` and `arrs : GAVar → List Int`; `loc : Var → Int`. Specs read it as `σ.lv "x"`, `σ.gv "n"`, `σ.arr "a"`. A never-assigned name reads `0`; an undeclared array is empty.
- Arrays are global fixed-length `Int` lists. Out-of-range accesses **fault** (`readOutOfBounds`/`writeOutOfBounds`); division or modulo by zero also **faults** (`divisionByZero`/`moduloByZero`).

## Expressions

| while language | meaning |
|---|---|
| `V "x"`, `G "n"`, `A "a" e`, `3`, `-e` | local, global scalar, array element `a[e]`, literal, negation |
| `e₁ + e₂`, `-`, `*` | arithmetic over unbounded integers |
| `e₁ / e₂`, `e₁ % e₂` | **Euclidean** division: `-7 / 2 = -4`, `-7 % 2 = 1`; zero divisor faults |
| `BV.add 32 e₁ e₂` (also `sub mul udiv urem sdiv srem band bor xor shl lshr ashr neg compl cast scast lit`) | width-limited operation, result within `[0, 2^w)` |
| `e₁ ==? e₂`, `!=?`, `<?`, `<=?`, `>?`, `>=?` | comparison operators |
| `b₁ &&? b₂`, `b₁ ||? b₂`, `!? b` | short-circuiting: `V "i" <? V "n" &&? A "a" (V "i") >? 0` cannot perform an out-of-range read |
| `BV.slt 32 e₁ e₂` (also `sle sgt sge ult ule ugt uge eq ne`) | comparisons at fixed width |

A numeral appearing where `Expr` is not expected requires an explicit type annotation: `(0 - 2147483648 : Expr)`.

## Commands

| while language | meaning |
|---|---|
| `SKIP` | no-op |
| `"x" ::= e` | assignment to a local |
| `G "n" ::= e` | assignment to a global scalar |
| `"a" ⟦i⟧ ::= e` | store into array element (also `A "a" i ::= e`) |
| `HAVOC "x"`, `HAVOCG "n"` | a local / global becomes an arbitrary integer; abstraction soundness also requires a justified state/effect frame (`translation.md`) |
| `FAIL` | triggers a fault (`assertionFailed`) |
| `ASSERT b` | faults when `b` is false |
| `STOP` | terminates path without an outcome: never checked (under-approximation) |
| `ASSUME b` | no execution continues when `b` is false |
| `c₁ ;; c₂` | sequential composition |
| `IF b c₁ c₂`, `WHEN b c` | conditional, single-arm conditional |
| `WHILE b c` | loop construct |
| `RET` | return from the enclosing procedure without a value |
| `RETURN e` | return the value of `e` |
| `"x" ::= CALL "f" [e₁, e₂]` | call with by-value arguments, its returned value into the local `x`; faults `noReturnValue` if `f` exits without a value |
| `CALL "f" [e₁, e₂]` | call, discarding any value |

## Procedures and programs

```lean
def f : Proc where
  params := ["n"]            -- bound to the argument values on entry
  locals := ["s", "i"]       -- zero on entry
  body := ...                -- ends with RETURN (V "s")

def main : Proc where
  params := []
  locals := ["t"]
  body := "t" ::= CALL "f" [G "len"] ;; G "r" ::= V "t"

def prog : Program where
  ints := ["len", "r"]                   -- global scalars: inputs and outputs
  arrays := [("xs", G "len")]            -- global arrays and their sizes
  procs := [("main", main), ("f", f)]
  main := "main"

example : checkProgram prog = true := by decide
```

- Every call runs on a fresh local frame (`params` bound to the arguments, everything else `0`) and the caller's locals come back unchanged after it; globals and arrays carry the callee's final contents. A result travels back through `RETURN e` and `"x" ::= CALL …`, not through a global.
- Lift calls into locals following the source's evaluation order. When a source evaluates `f(a)` ahead of `f(b)`, encoding `t = f(a) + f(b)` as `"t1" ::= CALL "f" [V "a"] ;; "t2" ::= CALL "f" [V "b"] ;; "t" ::= V "t1" + V "t2"` is appropriate (`Idioms.callMain`). When ordering is unspecified or short-circuited in the source, such behaviour must be preserved or order independence established; this illustration is not a general left-to-right translation rule.
- `main` receives no parameters. If the source lacks an entry point, `main` acts as harness: it reads the input globals, invokes the function, and stores its result in an output global such as `r`, which `post` reads as `e.state.gv "r"`.
- `checkProgram prog = true` (or `WfProgram prog := by decide`) checks that every name is declared, every call targets a declared procedure, no array size reads an array, and `main` exists without parameters. The audit reduces `LHL.checkProgram prog` in the kernel itself.

## Entry state

`IsEntryState prog σ` defines the states `spec.pre` is checked against: locals all `0`, global scalars arbitrary, and each declared array with arbitrary contents of the length its size expression evaluates to (a negative or faulting size gives an empty array, so `pre` should assert `0 ≤ len`). `Holds` ranges over every such state: anything excluded by source types must also be excluded via `pre` (for instance `0 ≤ x < 2^32` for a `u32` input).

For a concrete entry state use `LHL.Interp.mkEntry prog gv contents`, which the kernel can reduce (`LHL.Interp.entryState` builds `Std.HashMap`s, which it cannot). `gv` and `contents` are functions; `vals` and `arrs` build them from lists (absent names `0` / empty). Arrays are cut or zero-padded to their declared size. `LHL.Interp.isEntryState_mkEntry` proves the result an entry state when no array size reads an array (`prog.sizesArrayFree = true`, by `rfl`).

```lean
def input (xs : List Int) : State :=
  mkEntry prog (vals [("len", xs.length)]) (arrs [("xs", xs)])
```

## Running an encoding

Two interpreters, for two jobs:

| where | interpreter | why |
|---|---|---|
| `Verify.lean` (checks, refutations) | `LHL.Interp.run n F c σ hs`, through `LHL.Interp.runMain prog n σ hs` | plain functions, reduced by `decide`/`rfl` in the kernel; proved sound (`run_sound`) |
| `difftest/Run.lean` (native comparison, `#eval`) | `prog.exec fuel gvals contents hs` (`LHL.Program.exec` from module `LHL.Interp.Program`, built on the fast `frun`) | `Std.HashMap` state and in-place arrays: fast compiled, but not kernel-reducible, so never in `Verify.lean` |

```lean
-- r after running main from input xs, or none on a fault
def result (xs : List Int) : Option Int :=
  match runMain prog 100 (input xs) [] with
  | .done (.ok e, _) => some (e.state.gv "r")
  | _ => none

example : result [3, 9, 2] = some 1 := by decide
example : runMain prog 100 (mkEntry prog (vals [("len", 3)]) (arrs [("a", [1, 2, 3])])) [] =
    .done (.error .readOutOfBounds, []) := rfl
```

`100` is fuel; raise it for long runs. `run` ends in `.done (result, hs')`, `.blocked` (a false `ASSUME`, an undefined `main`), or `.outOfFuel`. The last argument `hs : List Int` is the **havoc oracle**: each `HAVOC`/`HAVOCG` takes the head of `hs` and continues with its tail, or `0` when `hs` is empty, so `[]` means "every havoc gives 0" and `[8]` makes the first havoc `8` (`examples/slot-python`). A result is an `Exit`: `e.state` is the final state, `e.retVal` the returned value (`none` when `main` fell through or left by `RET`).
