# TypeScript divergences

One entry per divergence found by any corpus: program, both outputs, cause, fix.
Newest last.

Found while writing the corpus (fixed):

- `function both(a: number | null, b: number | null) { if (a === null || b === null)
  return null; return Math.min(a, b); }` with `both(1, null)`: tsc+node `OK null`,
  lean `STUCK arguments of both outside its signature`. The frontend once
  intersected the JavaScript inference (which does not narrow through `||`, so it
  demanded both parameters be Numbers) with the TypeScript kinds, a signature
  narrower than tsc's types. Fix: the signature is exactly the TypeScript kinds and
  the body is checked against it; the kind checker narrows through `&&`/`||` in a
  condition (HW nullable `both`). A body the checker cannot prove is rejected,
  never run on a narrower domain.

Rejections found by probing (TypeScript-level holes; the JavaScript slice has
their analogues):

- `/// <reference lib="dom" />` then `return length;`: tsc accepts (the directive
  loads the DOM library despite `lib: ["es2022"]`), Node throws `ReferenceError`.
  Rejected: `///` anywhere in the text (R dom_reference; matching only at the
  start of a line is not enough: tsc also honours the directive after a block
  comment or a BOM, R dom_reference_after_comment; the JavaScript frontend still
  rejected the undeclared `length`). Without the directive tsc rejects `length` (R
  dom_global).
- `let y; y = x; return y;` and `const a = []; a.push(x);`: implicit `any` that
  `--strict` accepts. Rejected: no value of a type containing `any` (R
  implicit_any, evolving_array).

Frontend hang found by probing (fixed in the frontend):

- `const a = [[[...]]]` nested 2000 deep: the pinned tsc spent 63 minutes in
  `tsc -p --noEmit` (TS2321 "Excessive stack depth comparing types"), ignoring
  SIGTERM; nesting 120 takes 0.8 s, 150 1.5 s, 100 0.03 s. Fix: brackets nested
  deeper than 64 in the source text are rejected before tsc runs (R
  deep_array_literal), and every tsc and typed-API run is killed after 120 s (an
  error, never a verdict).

Frontend resource probes (fixed in the frontend):

- A 5000-deep `&&` chain and a 5000-deep `?:` chain: the frontend timed out (exit
  1 after 120 s: the type queries of the typed API grow with nesting; tsc itself
  checks a 3200-deep `?:` chain in 68 s), and a 5000-term `+` chain took 89 s
  before its rejection. Fix: the parse tree's depth is checked through the API
  without type checking before the tsc gate, and the typed dump stops at the
  bound before any type query (R deep_conditional, deep_and_chain; 0.4 s each).
- 801 one-line functions: translated, then Lean elaboration exceeded the drivers'
  300 s (462 s; the shared emitter's `rfl` lookup lemmas are quadratic). Fix: at
  most 100 functions (R too_many_functions; HW limits has exactly 100).
- `set_option maxRecDepth` was only appended by the hooks after the definitions;
  the frontend now emits it before them, so the translation itself elaborates at
  the nesting bound (HW limits `sum`, `ladder`, `nested`).

Oracle and identifier probes (fixed):

- `function f(...)` with the case `require [1]` (or `module [1]`): tsc+node `EXC
  TypeError` (the oracle's export line exported the CommonJS wrapper's binding),
  lean `STUCK unknown function require`: a loud divergence, but the oracle ran a
  function the program never declared. Fix: the oracle discovers the top-level
  function declarations from the emitted program's syntax (`decls.cjs`, the pinned
  Acorn) and refuses a case naming anything else (an `error`); HW declarations
  (commented-out functions and names in strings are not declarations).
- `function é(x)` with the case `é [1]`: agreed, but only by luck of the encoding
  path (tsc emit, Acorn, the export line, the drivers' `[\w.]+` case regex, Lean
  string literals). Non-ASCII, escaped (`\u0061b`, whose case must say `ab`) and
  `$` names (which the case regex would skip silently) are now rejected.

Found by review, fixed in the frontend:

- `function 𝒇(): number { return 1; } function f(): number { return 𝒇(); }`
  (U+1D487, outside the BMP): accepted, oracle `OK 1`, the generated lookup
  theorem failed to elaborate (the shared emitter spelled the name with JSON
  surrogate escapes; fixed for every language in `Core/Frontend/lean_module.py`).
  Every non-ASCII, escaped or `$` identifier is now a rejection (R
  astral_identifier).
- `function f(): [] { return []; }`: tsc accepts, Node `OK []`, the frontend
  crashed (exit 1): the pinned typed API panics in `getTypeAtLocation`
  (`interface conversion: checker.TypeData is *checker.TypeReference, not
  *checker.TupleType`) on values of an empty tuple type (`const a: [] = []`,
  `[[]]`; not on `[][]`, a `[]` parameter or `number[] | []`, measured). Fix:
  empty tuple types anywhere in the tree are rejected before any type query (R
  empty_tuple_return, empty_tuple_covariant, empty_tuple_union_param), and any
  other failure of the typed API's server on a program is a rejection naming it
  (exit 3; a setup error or a kill by signal stays an error). Checked by removing
  the empty-tuple check in a copy: the panic then gives `REJECT the pinned
  TypeScript typed API failed on this program (Error: panic: ...)`, exit 3.
