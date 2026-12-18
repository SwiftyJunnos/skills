# TypeScript

A first slice: TypeScript programs the pinned tsc
7.0.2 accepts under `--strict`, whose emitted JavaScript lies in the JavaScript
slice (`Languages/JavaScript/README.md`), with parameter types made of `number`,
`boolean`, `null`, `undefined`, arrays and tuples. Everything else is rejected by
the frontend with a reason.

| Part | Content |
|---|---|
| `Semantics/` | `Interp.lean`: TypeScript runs as JavaScript after type erasure; a translated program is a `Js.Program`, run by `Js.run` |
| `Tests/` | unit tests, including a `decide +kernel` run |
| `Frontend/` | `ts2lhl.py` (tsc gate, typed tree via `ts_dump.mjs`, then tsc's emitted JavaScript through `js2lhl.py`), `tsproject.py` (the controlled project) |
| `Conformance/` | `handwritten/`, `reject/`, `oracle/hooks.py` |
| `oracle.toml` | the pin: tsc 7.0.2 (native), run on Node 24.21.0 |
| `Frontend/FEATURES.md` | the classification of every `SyntaxKind` of the pinned TypeScript, and the checks on forms and types |
| `DIVERGENCES.md` | divergences found, with cause and fix |

## Oracle

`oracle.toml` pins TypeScript 7.0.2, the native (Go) compiler: npm `typescript@7.0.2`
with its platform binary `@typescript/typescript-linux-x64@7.0.2`, whose `tsc` is
checked by its sha256, and the whole platform package (with the `lib.*.d.ts`
files tsc checks against) by a hash, on every frontend and oracle run. `$LEANSEM_TS` (required) names the npm
directory holding `node_modules/typescript`. A program is compiled in a controlled project
(`Frontend/tsproject.py`: a fresh directory, `prog.ts` and the `tsconfig` of
`oracle.toml`: strict, target ES2022, CommonJS, `lib: ["es2022"]` only, `types: []`,
noUncheckedIndexedAccess, noImplicitReturns, isolatedModules, noEmitOnError); tsc
runs with an empty environment. The gate `tsc -p tsconfig.json --noEmit` must exit
0; then tsc emits `out/prog.js`, which runs exactly as a JavaScript program does
under the JavaScript oracle (`Languages/JavaScript/README.md`, "Oracle": the pinned
Node 24.21.0, instrumented for `RANGE`, strict CommonJS, `NODE_OPTIONS=""` only).

A case may name only a function the program declares at top level: the oracle
finds the declarations from the emitted program's syntax
(`Conformance/oracle/decls.cjs`, the pinned Acorn), never from its text; a case
naming anything else (`require`, `module`, a commented-out function) is an
`error`, not a verdict. Identifiers are ASCII letters, digits and `_`, written
without escapes: non-ASCII, `\u` escaped and `$` names are rejected (exit 3), as
they would have to agree across tsc's emit, Acorn, the oracle's export line, the
drivers' case regex and Lean string literals.

## Outcomes

JavaScript's: `OK <value>` (`undefined`, `null`, `true`/`false`, integers in full,
`[a,b]`), `EXC <constructor name>` (`RangeError`, `TypeError`, `ReferenceError`,
`Error`), `RANGE` (a Number result beyond 2^53 - 1, reported by both sides),
`RESOURCE` and `FUEL` dropped only as `Languages/JavaScript/Conformance/oracle/hooks.py`'s
`undecided` says. Case arguments are JSON (safe integers, booleans, `null`, arrays,
`{"undefined": true}`); a call whose arguments lie outside the function's
TypeScript parameter types (by kind) is refused by `Js.run` (`STUCK`), never run.

## Why the interpreter is JavaScript's (not `Core/`, not a new one)

TypeScript's run-time semantics is JavaScript's: tsc erases types and, at target
ES2022 with emit-producing constructs rejected, emits the program itself. So the
interpreter is `Languages/JavaScript/Semantics/` (its own, not `Core/`, for the
reasons in `Languages/JavaScript/README.md`: arrays with identity, doubles, no
undefined behaviour, thrown classes), and the frontend translates tsc's emitted
JavaScript through the JavaScript frontend: one definition of the run-time
behaviour, tested by both languages' corpora. `Semantics/Interp.lean` only names
it (`Ts.Program`, `Ts.run`). What TypeScript adds is static and lives in the
frontend: only programs the pinned tsc accepts are translated, and the parameter
types bound each function's signature.

## Limits

- **Numbers** (`number` = IEEE double): only safe integers (`|n| <= 2^53 - 1`), as
  JavaScript. Literals beyond, and non-decimal or non-integer literals (`0x10`,
  `1_000`, `1e999`, `1.5`), are rejected on the emitted program's raw text (tsc
  emits literals verbatim); a `+`/`-` result beyond is `RANGE` on both sides.
  `*`, `/`, `%`, `**`, bitwise operators are rejected. `-0` is not distinguished.
- **Recursion and stack depth**: rejected, as JavaScript (a cycle in the call
  graph; a call path whose stack weight, measured on the emitted ESTree, exceeds
  20 000; syntax nested deeper than 200 nodes in either tree). Stack overflow is
  never reached, so it is not modelled. The stack bound is frame-size aware
  (a frame weighs its function's ESTree node count plus 32: parameters, locals
  and expression size all count), measured on the pinned Node with a 4x margin
  (`Languages/JavaScript/README.md`, "Limits"); checked again on TypeScript
  shapes: chains of 150-local, 150-parameter and 1000-parameter frames below the
  bound, ending in a 65 536-element spread push, agree with the oracle (HW limits
  `w0`), heavier ones are rejected (R heavy_frames).
- **Frontend resources**: every walk is iterative or depth-bounded, and depth is
  checked before any work superlinear in it: brackets nested deeper than 64 in
  the source text (tsc: 63 minutes on a 2000-deep array literal), then the parse
  tree deeper than 200 nodes through the pinned API without type checking (tsc
  checks a 3200-deep `?:` chain in 68 s; the type queries on a 5000-deep `&&`
  chain took over 200 s), are rejections before tsc checks the program; tsc and
  API runs are killed after 120 s (an error, never a verdict). At most 100
  functions (the emitted lookup lemmas make Lean's elaboration quadratic: 400
  functions take 117 s). `set_option maxRecDepth 100000` is emitted before the
  definitions, so programs at the nesting bound elaborate (HW limits).
- **Arrays**: no size limit modelled except spread: `push(...xs)` beyond 65 536
  elements is `RESOURCE` (dropped against a value or V8's `RangeError`). Indexing
  out of range is `undefined`, `slice` clamps and counts negative bounds from the
  end, as JavaScript (no bounds error).
- **Loops** are bounded by the harness fuel (100 000 steps): a longer terminating
  loop is a loud `FUEL` against the oracle's value (a divergence the gate reports),
  never a wrong answer.
- **Types**: TypeScript's types are trusted only for parameter kinds (the
  signature); element types and narrowing are re-checked by the JavaScript kind
  checker, so unsound corners (array covariance, `any`, `as`, `!`, `@ts-ignore`)
  cannot make an accepted program reach an unmodelled coercion.

## Gaps (not in the first slice)

Strings, objects and interfaces, classes, enums, namespaces, modules
(`import`/`export`), generics, function types, closures and arrow functions,
`try`/`catch`, `for-of`, `switch`, `??` and `?.`, optional/rest tuple elements,
`readonly`, `unknown`, empty tuple types `[]` (the pinned typed API panics on
them), default parameter values, truthiness and `typeof`
narrowing, element arithmetic (`xs[0] + 1` even after a check), and everything the
JavaScript slice lacks (`Languages/JavaScript/README.md`, "Gaps"). No generator,
mutants or trusted suite yet (the trusted suite is to be the TypeScript
conformance suite at typescript-go 2bd066d8 / TypeScript 4d4f005c;
`lang_gates` skips the absent steps by name).
