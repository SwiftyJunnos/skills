# Tools

Language-independent drivers (difftest, mutation).

## The results store

Every expensive result is stored under `$LEANSEM_RESULTS/<layer>/<key>`, where the key
is a hash of everything the result depends on, so an entry is either valid or never
looked up. A CI may persist the store between runs; a cold run
(an empty store) recomputes everything and must agree.

| Layer | Content | Key: hash of |
|---|---|---|
| `oracle` | compiler outputs and discard reason per mode | program, `oracle.toml` |
| `frontend` | translation, rejection reason, or a timeout with its budget | program, `Frontend/`, the slice definition, the compiler AST version |
| `lean` | the interpreter's verdict | the run file, the sources of its import closure, their `lakefile.toml` entries, the toolchain |

A semantics-only change thus re-runs only the interpreter on accepted programs; a
frontend change re-runs the frontend and the interpreter where a translation changed;
a new oracle pin re-runs the oracle. Drivers must read and write through this store and
never key an entry by branch, time or path.
The drivers also key on the oracle's identity (compiler version string, its local
flags, the wrapper and printer files): stricter, never staler.

A `lean` key holds exactly what the run reads (`results.lean_inputs`): the run file
(the translation and the harness call); the source of every module of this project
in the import closure of the run file's header, by path (the interpreter, the
library models, the harness, and what they import), so an edit to a proof, a test
or another language's library reruns nothing; the `lean_lib` entries of
`lakefile.toml` those modules belong to, and the package settings that can change
elaboration (everything but the names, descriptions, targets, drivers and
dependencies), so an unrelated lakefile edit reruns nothing; `lean-toolchain`
(which pins the toolchain's own libraries); and, only when the closure imports a
dependency's module, the `require` entries and `lake-manifest.json`.

## Drivers

The conformance drivers, per language; each prints one JSON line per program and
exits 1 on a divergence.

Shared by every language:

| Driver | Does |
|---|---|
| `results.py` | the results store (above) |
| `shard.py I/N PATH ...` | the I-th of N slices of a program list (by a hash of each program's last two path components, so adding a program moves no other): the N slices partition it, so a CI can split a gate's program list across jobs (`LEANSEM_SHARD`, `ci/check.sh`) and the drivers' `--shard` take the same spec; `shard_test.py` checks the partition |
| `Harness/` | the Lean side: rendering each language's outcomes in the outcome format (below) |

Shared by every language with a plug-in (`Languages/<L>/Conformance/oracle/hooks.py`):

| Driver | Does |
|---|---|
| `langdriver.py --lang L [--jobs N] PROGRAM ...` | frontend, oracle and interpreter on each `lhl-case:` line; verdicts agree, diverge, rejected, unexpected-reject, reject-ok, reject-wrong, reject-missing, discarded, error (the failing set: diverge, error, reject-missing, reject-wrong, unexpected-reject); `error` also for a frontend crash (exit other than 0 or 3) and an output line count other than the case count; a case is discarded only when `hooks.undecided` says both sides failed to decide it alike; `--smoke` runs the oracle smoke test; `--shell` prints the gate settings for `ci/check.sh`; `--mix PROGRAM ...` prints the oracle's outcome mix (cases ending OK, EXC by class, other) from the results store; `run_programs(paths, hooks, jobs)` returns the verdict rows, for suite runners |
| `langmutate.py --lang L [--only ID] [--jobs N] PROGRAM ...` | each mutant of `Languages/<L>/Conformance/mutants.py` must be killed (a divergence, an unexpected rejection, a rejection program accepted or rejected for another reason, or a Lean timeout); the unmutated corpus must pass first, and an infrastructure error is reported as such, never as a kill |

Python (`Languages/Python/README.md`):

| Driver | Does |
|---|---|
| `pydifftest.py [--jobs N] PROGRAM.py ...` | `langdriver.py --lang Python`; Python's undecided cases: Lean `RESOURCE` against a MemoryError or a value, Lean `FUEL` against an oracle `TIMEOUT` |
| `pysuite.py [--run-oracle] [--jobs N]` | CPython's `Lib/test` at the pinned tag (`corpora/manifest.toml`, `cpython`): the oracle passes the selected modules; their closed assertions are difftested (`langdriver.run_programs`) |
| `pyfeatures_test.py` | every concrete `ast` node class classified in `Frontend/FEATURES.md` as `py2lhl.NODES` says; every `reject/` program rejected for its `# expect-reject:` reason |
| `pymutate.py [--jobs N] PROGRAM.py ...` | `langmutate.py --lang Python` |
| `Harness/Python.lean` | the Lean side: rendering outcomes as `oracle.py` does |

## The outcome format

One line per case, the same from the oracle and from the Lean harness:

| Line | Meaning |
|---|---|
| `OK <value>` | the call returned `<value>` |
| `EXC <class>` | an exception escaped the call: its most-derived class's name |
| `FUEL` | the interpreter ran out of fuel (Lean side) |
| `TIMEOUT` | the oracle did not finish the case in its time budget |
| `STUCK <why>`, `ABRUPT <...>` | Lean side only, always a divergence: the semantics got stuck, or ended abruptly in a way no call should |

Also `RESOURCE` (Lean side): an implementation limit the semantics models was
exceeded.

Values: `None` (no value), `True`, `False`; integers in decimal; strings `s<n>:<text>`, with
`n` the length in Unicode code points (each language's oracle converts) and
`<text>` escaped so the outcome stays one line: every C0 control (U+0000-U+001F),
DEL, U+0085, U+2028 and U+2029 as `\uXXXX` (four lowercase hex digits), a
backslash as `\\`, everything else as is; tuples
`(a,b)` and lists `[a,b]`, comma-separated without spaces. For a language without
exception classes its README fixes what `EXC` names (C: `EXC abort` for death by
SIGABRT, `EXC ub` for a sanitizer's report of undefined behaviour). Which mismatches
between undecided outcomes are discarded is the hook's `undecided`, never wider
than "both sides failed to decide the case". Each side prints exactly one line per
case; any other line count is an `error`. A whole-program oracle timeout is never
a verdict: the driver reruns each case alone, and a case that still times out is
`TIMEOUT`.

## Adding a language: the files to create

Copy `Languages/_template/` to `Languages/<L>/` (`ci/check.sh` skips `_` names) and
fill in; delete an optional file you do not write yet (`lang_gates` skips it with
a named step; a skeleton left in place fails):

| File | Content |
|---|---|
| `README.md` | the parts, and how the language's results map to the outcome format |
| `oracle.toml` | compiler, version, flags, target (needs maintainer review) |
| `Semantics/`, `Proofs/`, `Tests/` | the interpreter, its proofs, unit tests; `lean_lib` entries in `lakefile.toml` |
| `Frontend/<l>2lhl*`, `Frontend/FEATURES.md` | the frontend (`--src P --module T`; exit 0 a translation, 3 a rejection) and the classification of the whole AST |
| `tools/Harness/<L>.lean` | renders the interpreter's outcomes in the outcome format |
| `Conformance/oracle/hooks.py` | required: the plug-in (below; needs maintainer review: it defines agreement) |
| `Conformance/mutants.py` | optional: `MUTANTS = [(id, file, old, new)]` |
| `Conformance/features_test.py` | optional: exit 0: every AST node kind classified in `FEATURES.md`, every rejection program rejected for its reason |
| `Conformance/generators/gen.py` | optional: `--seed S --count N --out DIR`, a fifth held out |
| `Conformance/suite.py` | optional: the trusted suite (below) |
| `Conformance/handwritten/`, `reject/` | required: programs with `lhl-case:` lines, rejection programs with `expect-reject:` |
| `ci/check.sh` | nothing: a language with `hooks.py` runs `lang_gates <L>`; add it to CI |

### Language plug-ins


A language needs no case in `ci/check.sh`: `lang_gates <L>` reads
`Languages/<L>/Conformance/`. Required: `oracle/hooks.py` (below), and programs in
`handwritten/` and `reject/`. Optional, each skipped with a named `SKIPPED` step
when absent (a first slice may start without them):
`features_test.py` (exit 0: every node kind classified, every rejection program
rejected for its reason), `generators/gen.py` (`--seed S --count N --out DIR`, a
fifth held out), `mutants.py` (`MUTANTS = [(id, file, old, new)]`, the `--full`
mutation run) and `suite.py` (the trusted suite: `--run-oracle --jobs N`, verdict
JSON lines and `"layer"` lines, exit 0 with a `skipped` line when its corpus is
absent; it extracts programs and judges them with `langdriver.run_programs`). It
runs unit tests, the oracle smoke test, the features test, handwritten and
rejection programs, the generated dev corpus, the trusted suite, and with
`--full` the mutation run.
Python's `features_test.py`, `generators/gen.py` and `suite.py` delegate to
`tools/pyfeatures_test.py`, `genpy.py` and `tools/pysuite.py`.

`langdriver.py`, `langmutate.py` and `lang_gates` load `Languages/<L>/Conformance/oracle/hooks.py`, which defines:

| Name | Is |
|---|---|
| `COMMENT`, `EXT`, `ORACLE_NAME` | the line-comment prefix of `<COMMENT> lhl-case: FUNC ARGS_JSON` (FUNC matches `[\w.]+`) and `<COMMENT> expect-reject: REASON` (first line); the program extension; the oracle's key in a `diverge` line |
| `FRONTEND` | the frontend's path, relative to the repository (a mutant run passes the copy's) |
| `translate(path, frontend)` | `{rc, stdout, stderr}`: rc 0 a translation, 3 a deliberate rejection with one stderr line `REJECT <reason>` (both cached; an `expect-reject:` reason must appear in it word-bounded), anything else a crash (an `error`, not cached): a frontend never maps its own internal errors to exit 3 |
| `frontend_identity(frontend)`, `oracle_identity()` | lists of what each layer's results depend on besides the program (and the cases): every file the frontend imports, and the parser's version; the oracle, its pin and wrappers, and the oracle's environment. The oracle runs with a fixed environment declared in `oracle.toml` (`env`), never inherited from the caller, and that environment is part of `oracle_identity`. The driver adds the hooks file's hash, and to every frontend key the shared emitter `Core/Frontend/lean_module.py` |
| `run_oracle(path, cases)` | one outcome line per case, or None for a whole-program timeout (not cached; the driver then calls it once per case). A compiled oracle compiles once per program, runs each case in its own process with a per-case timeout (`TIMEOUT`); an uncaught throw or panic is that case's `EXC`; a failed compile raises (`error`). Typed languages may carry types in the JSON arguments, or read the program for the signature |
| `lean_prepare(translation)`, `lean_case(func, args)` | the run file: header and module; one `#eval` line per case, fuel included; string arguments through the frontend's own Lean string-literal encoder (a frontend in Python: `Core/Frontend/lean_module.lean_str`) |
| `undecided(oracle_line, lean_line)` | whether a case is dropped |
| `split_outcome(oracle_line)` | optional: `(compared, note)`, the part of an oracle line compared with Lean's and a note (or None) the driver keeps in the verdict row (`oracle_notes` of an `agree` row; a `diverge` row shows the whole line); absent: the whole line, no note. C: an `EXC ub` case's build outcomes, which are undefined and so shown, never compared |
| `smoke_case()` | `(program text, cases, expected line)` for the oracle smoke test |
| `BUILD_TARGETS`, `COPY`, `MUTANT_LEAN_TIMEOUT` | mutation runs: the targets a mutant builds, what is copied into its temporary directory, the Lean timeout in seconds |
| `UNIT_TARGETS`, `GEN_DEV`, `oracle_description()` | the gates: unit-test targets; `(seed, count)` of the generated dev corpus; a line naming the oracle |
