# Hack

A first slice: 64-bit wrapping `int`, `bool`,
`?int`, `vec<int>` with value semantics, tuples, `C\count`, `Vec\slice`,
`Vec\concat`, `(int)min(...)`, `+ - < <= > >= === !==`, `&& || !`, `?:`,
`if`/`else`, `while`, `for`, `break`/`continue`, `list(...) =`, calls,
`throw new C('...')` for twelve SPL exception classes. Everything else is
rejected by the frontend (exit 3) with a reason.

| Part | Content |
|---|---|
| `Semantics/` | values (`Value`: ints, bools, null, vecs by value; the declared types), syntax (`Syntax`), the interpreter (`Interp`) |
| `Tests/` | unit tests against the pinned HHVM's results, two `decide +kernel` runs |
| `Frontend/` | `hack2lhl.py` (the translator), `hacktool.py` (the pinned toolchain, shared with the oracle) |
| `Frontend/FEATURES.md` | the classification of every AST, token and trivia kind of the pinned `hh_parse` |
| `Conformance/` | `handwritten/` (11 programs), `reject/` (73), `oracle/hooks.py`, `features_test.py`, `mutants.py` |
| `oracle.toml`, `oracle.ini` | the pin, and the oracle's own HHVM configuration |

## Oracle

`oracle.toml` pins HHVM 6.79.0-dev, a development build of HHVM, the open-source
Hack runtime (compiler id `ad0fa1df`, sha1 `0af1017f...` checked on every run),
run as the bare binary with `--no-config -c Languages/Hack/oracle.ini
-vEval.Jit=0` (the interpreter; no wrapper, no system config), with the
environment `LC_ALL=C TZ=UTC` and nothing inherited. `$LEANSEM_HHVM` names the
binary (default: `hhvm` on PATH). Each case runs in its own process: the program with
a harness appended (`hooks.py`: an `<<__EntryPoint>>` `lhl_main` calling the
function on literal arguments inside `try`, printing `OK <value>` or
`EXC <class>`). The harness's names use the prefix `lhl_`, which the frontend
reserves; it calls only builtins, which a program cannot redeclare. Anything
else HHVM prints (a fatal error, e.g. a stack overflow) is the outcome
`FATAL ...`, which the interpreter never produces, so it is always a divergence.
Declarations are found by the frontend from the parse tree, never by a regex;
the harness calls the case's function by name, checked to be an ASCII
identifier.

## Frontend (compile first, fail-closed)

`hack2lhl.py --src FILE.hack --module T`:

1. raw text: ASCII only, no `<?hh` header, at most 200 000 bytes, bracket
   nesting at most 200 (`hh_parse` is quadratic on deep parentheses: 3 200
   nested parentheses take more than 60 s). The nesting is measured by a small
   lexer that skips what hh_parse skips (`//` to the line end, `/* */`
   unnested, `'...'` with backslash escapes, a leading `#!` line) and matches
   brackets on a stack: a closer that closes nothing open, or the wrong opener,
   is a rejection (`unbalanced brackets`), so comment or string brackets cannot
   cancel code brackets. Double-quoted strings, backticks and heredoc/nowdoc
   (which hide code brackets in other ways) are rejected here. XHP bodies hide
   brackets too, but whether `<` opens one depends on the parser's context:
   XHP is rejected after parsing, and a parse that outlasts the 120 s timeout
   is a rejection (`hh_parse failed: no result within 120 s`);
2. the pinned `hh_parse --full-fidelity-json` (schema `2026-10-06-0001`) with a
   1 GiB stack (it recurses: 1 600 nested `if`s crash it under 8 MiB); a tree
   deeper than 150 syntax nodes or with more than 20 000 is rejected, measured
   iteratively before any recursive walk; every AST, token and trivia kind is
   looked up in the tables of `FEATURES.md`;
3. HHVM's own compile check (`hhvm -l`, which rejects assignments and
   increments inside expressions) and the pinned typechecker (silent: an error
   or a warning is a rejection)
   (`hh_server --check --no-load` on a
   fresh root holding only the program and an empty `.hhconfig`, with an empty
   `hh.conf` via `HH_LOCALCONF_PATH` and `HH_TEST_MODE=1`, so neither
   `/etc/hh.conf` nor any other host setting applies); both must accept;
4. the translation with the slice's static kinds: every expression is `int`,
   `?int`, `null`, `bool`, `vec<int>`, a tuple of these, or `void`; a local has
   one kind (the join of its assignments: `int`, `null`, `?int` join to
   `?int`). The typechecker guarantees non-null where an int is used (its null
   refinement); the kinds reject what the typechecker admits but the slice does
   not model: `min` only as `(int)min(...)` over `int`s (HHVM's `min` takes
   `mixed`), no other cast, vec elements and appended values are `int`, a tuple
   is indexed by a literal, `==`/`!=` (loose comparison) are rejected (as tokens).

The JSON decoder's own recursion limit (a tree too deep for it) is a rejection
too. A toolchain that is not the pin (sha1 of `hhvm`, `hh_parse`, `hh_server`)
is exit 1 with `ERROR toolchain not the pin (oracle.toml): ...`, never 3. A
pinned tool that runs and gives no verdict is a rejection naming the tool, exit
3 `REJECT <tool> failed: <reason>`: no result within 120 s, killed by a signal,
a nonzero exit without a verdict (`hhvm -l`: a verdict is exit 0 with "No syntax
errors detected" or exit 127 with "Fatal error"; `hh_server`: "No errors!" or
an ERROR/WARN line), output that is not JSON. `features_test.py` injects each
fault at each tool (the pin checks real) and runs one real `hh_parse` timeout.

## Why the interpreter is not `Core/`

`Core/` (C++ and Rust) has undefined behaviour on overflow and C++'s value
categories; Hack has none of it: int overflow wraps, failures are exceptions
of a class (`OutOfBoundsException`, `HH\InvariantException`, ...), `null` and
`?int` belong in the rules, and a vec is a value type with copy-on-write
(assignment, passing and returning copy observationally). So, like Python,
`Languages/Hack/Semantics/` holds its own interpreter, built the same way
(executable, structurally recursive on fuel, with a step budget bounding the
whole run's work (Limits, "Work"), kernel-evaluable: `Tests/Interp.lean`
has two `decide +kernel` runs) and checked by the same drivers. A vec is a Lean
list held by value in the locals; there is no heap, because nothing in the
slice can alias a vec.

## Outcomes

`OK <value>`: ints in decimal, `true`/`false`, `null`, a vec or a tuple as
`[a,b]` (a tuple is a vec at run time: `tuple(1, null) === vec[1, null]` on the
pinned HHVM); a `void` function's result is `null`. `EXC <class>` is the
exception's `get_class` (e.g. `EXC HH\InvariantException`). The interpreter's
`FUEL` is dropped only against an oracle `TIMEOUT` (20 s per case), `RESOURCE`
(a vec longer than 2^24) only against a value or a fatal error.

## Limits

- **Integers.** `int` is 64-bit two's complement; `+`, `-`, unary `-`, `++`,
  `--`, `+=`, `-=` wrap (measured: `PHP_INT_MAX + 1 === PHP_INT_MIN`,
  `-PHP_INT_MIN === PHP_INT_MIN`, also in constant expressions). Literals are
  decimal, checked on the raw token (`9223372036854775808` is a compile error;
  hex, octal, binary, `1_000` and floats are rejected); `PHP_INT_MAX` and
  `PHP_INT_MIN` are the only names.
- **Recursion and stack depth.** Recursion (a cycle in the call graph) is
  rejected. The stack depth is bounded statically: a call path's weight, the
  sum over its functions of (locals + syntax nodes + 16), must be at most
  8 000; a function has at most 128 locals; at most 64 functions. Measured on
  the pinned HHVM (interpreter, `hhvm.vm_stack_elms = 16384`, set in
  `oracle.ini`), each run under a 20 s timeout: chains of 64 functions with 128
  locals and a 64-element vec literal each run (weight about 64 x 450 = 28 800);
  128 such functions overflow the stack (`Fatal error: Stack overflow`); 256
  functions of 100 locals overflow. The bound is about a quarter of the
  smallest measured failure; `handwritten/bounds.hack` runs a 63-function
  chain of weight 7 879 with 32-character names (both sides agree);
  `reject/deep_chain.hack` is rejected. Expression nesting is bounded by the
  150-node depth (HHVM itself segfaults on 2 000 nested `if`s).
- **Lean.** At most 64 functions with names of at most 32 characters (the
  shared emitter's lookup lemmas compare names); `set_option maxRecDepth`
  precedes the translated definitions.
- **vec size.** A vec longer than 2^24 is `RESOURCE` (HHVM's 16 GiB memory
  limit decides).
- **Work.** `Hack.run P fuel steps` takes two bounds: `fuel` (100 000) bounds
  the recursion (a loop's iterations, the nesting of statements, expressions
  and calls), `steps` (5 000 000, `STEPS` in `Conformance/oracle/hooks.py`)
  bounds the whole run's work: every `eval`, `exec` and call takes a step,
  every list operation of core Lean (a local's lookup, a vec's construction,
  copy, slice, index or count) a step per 32 cells, and every walk that runs
  the interpreter's own code per element (`===`, a call's type checks, a
  local's update, a call's lookup by name) a step per element, charged before
  it runs (`Semantics/Interp.lean`, header). A run beyond either is `FUEL`,
  dropped only against `TIMEOUT`; against a value it is a divergence, loud and
  documented (`DIVERGENCES.md`, "FUEL"). Measured with `#eval` (a step about
  0.6 us, a list cell about 1/50 of a step): every probe shape ends within
  about 6 s per case, among them three nested loops of 400, a tree of 2^25
  calls, a 2^20-element vec compared, passed, returned or indexed a million
  times, 120 locals, and 63 functions with 32-character names called 10^8
  times (that program's 26 s go to elaborating its 63 definitions, before
  the run). `handwritten/work.hack` (20^3 iterations, 2^10 calls, 1 000 walks
  of a 100-element vec) runs within the budget; `Tests/Interp.lean` checks
  that a budget too small for a nested loop or a tree of calls is `FUEL`.
- **Identifiers.** ASCII only (the whole source is ASCII); function names are
  case-insensitive in Hack, so two names equal up to case are rejected (the
  typechecker also rejects them, and a call spelled in another case).
- **Builtin names.** A function named like a builtin of the pinned HHVM, up
  to case, is rejected: the typechecker accepts some (`is_array`, `_`; its
  HHIs do not list every builtin), but HHVM fatals "Cannot redeclare". The
  list is read by program from the pinned binary
  (`get_defined_functions()['internal']` under the oracle's flags, 2 954 names,
  2 309 distinct in the global namespace or directly in `HH`, by last name),
  cached per binary sha1 and ini (`hacktool.builtins`).

## Gaps (not in the first slice)

- **CI.** The pinned HHVM, `hh_parse` and `hh_server` are development builds
  without a release download. `ci/check.sh Hack` runs where a matching HHVM is installed (the
  three binaries of `oracle.toml`'s sha1s, on PATH or named by
  `$LEANSEM_HHVM`, `$LEANSEM_HH_PARSE`, `$LEANSEM_HH_SERVER`); not in CI: the
  matrix has no Hack entry. Recorded in
  `DIVERGENCES.md` too.
- Strings (beyond an exception message), floats, `dict`/`keyset`/shapes,
  classes and methods, closures, generics, `foreach`, `switch`/`match`,
  `try`/`catch`, `do`, `??`, `is`/`as`, other casts, `*`/`/`/`%`/bitwise
  operators, HSL functions other than `C\count`/`Vec\slice`/`Vec\concat`,
  default and `inout` parameters, attributes, namespaces, async.
- No generator or trusted suite yet (the public facebook/hhvm commit
  `cad21589` is pinned in `oracle.toml` as the suite's stand-in;
  `lang_gates` skips the absent steps by name); `Conformance/mutants.py` has
  two mutants. No Sym/Mono proofs.

## Oddities

- The typechecker gets a stub `scribe_cat` (drains its input) first on its
  PATH (`hacktool.typecheck`), so it never blocks on one. A run without a
  verdict is a rejection naming it (`hh_server failed: ...`, exit 3), never a
  translation.
- The HSL source at the suite commit defines `Vec\slice`'s order of checks
  (length, then offset); the interpreter follows it and the corpus confirms it.
