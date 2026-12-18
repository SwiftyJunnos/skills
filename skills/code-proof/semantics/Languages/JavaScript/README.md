# JavaScript

A first slice: safe integers, booleans, `null` and `undefined`, arrays with
identity, `slice`/`concat`/`push`, `Math.min`, `let`/`const`, `if`, `while`, `for`,
calls, `throw new RangeError(...)`. Everything else is
rejected by the frontend with a reason.

| Part | Content |
|---|---|
| `Semantics/` | values (`Value`: heap-allocated arrays, safe integers), syntax (`Syntax`), the interpreter (`Interp`) |
| `Tests/` | unit tests against Node's results, including a `decide +kernel` run |
| `Frontend/` | `js2lhl.py` (`node --check`, then the pinned Acorn's ESTree via `acorn_dump.cjs`, to the slice's syntax, fail-closed; `jstypes.py` the static kind checker and the Lean rendering) |
| `Frontend/FEATURES.md` | the classification of every Acorn node type, operator and declaration kind |
| `Conformance/` | `handwritten/`, `reject/`, `oracle/` (`hooks.py`, `oracle.cjs`), `features_test.py` |

## Oracle

`oracle.toml` pins Node 24.21.0 (V8 13.6.233.17-node.53), the official linux-x64
binary, checked by its sha256 on every run. `$LEANSEM_NODE` names it (default `node`
on `PATH`), `$LEANSEM_NODE_DEPS` (required) the directory holding Acorn 8.19.0 in
`node_modules/acorn` (`npm install acorn@8.19.0` there). Programs run as strict-mode CommonJS from a `.cjs` copy in a
fresh directory, with `NODE_OPTIONS=""` and nothing else in the environment.

## Outcomes

`OK <value>` (`undefined`, `null`, `true`/`false`, integers in full, `[a,b]`), or
`EXC <constructor name>` for a value thrown out of the call (`RangeError`,
`TypeError`, `ReferenceError`, `Error`). `RANGE` is a Number result beyond 2^53 - 1, on
both sides: the oracle runs an instrumented copy of the program
(`Conformance/oracle/instrument.cjs`) that checks every `+`/`-` result and ends the
case at the first unsafe one, where the interpreter's `mkNum` does. The
interpreter's `RESOURCE` and `FUEL` are dropped only against the oracle outcomes
`hooks.undecided` names.

## Why the interpreter is not `Core/`

`Core/` is the C++ slice's interpreter (namespace `Cxx`), shared with Rust: values
are trees with value semantics, integers carry a kind and a range with undefined
behaviour on overflow, and `Abrupt` has `ub`. JavaScript fits none of it: arrays are
objects with identity (`ys = xs; ys.push(1)` changes `xs`, `[] === []` is false),
Numbers are doubles (the slice keeps the safe integers, and leaving them is not
undefined behaviour but rounding), there is no undefined behaviour, errors are
thrown objects of a class, and `undefined`, `null` and truthiness belong in every
rule. So, like Python, `Languages/JavaScript/Semantics/` holds its own interpreter,
built the same way (executable, structurally recursive on fuel, kernel-evaluable:
`Tests/Interp.lean` has a `decide +kernel` run) and checked by the same drivers.

## Limits

- **Numbers.** Only safe integers (`|n| ≤ 2^53 - 1`). Literals beyond are rejected
  on their raw text; `+`, `-`, unary `-` results beyond are the outcome `RANGE`.
  JavaScript continues with a rounded double; the instrumented oracle stops the
  case there with `RANGE` instead (an `+`/`-` of two safe integers is unsafe as a
  double exactly when it is as an integer: rounding is monotonic and 2^53 is a
  double), so both sides agree on where the slice ends, and the case is compared.
  `*`, `/`, `%`, `**`, bitwise operators and non-integer literals are rejected.
  `-0` is not distinguished from `0` (nothing in the slice observes it).
- **Stack depth** is not modelled; programs that could reach V8's stack limit are
  rejected. Recursion (a cycle in the call graph) is rejected, and so is a call
  path whose stack weight exceeds 20 000 (`js2lhl.check_stack`: the sum over the
  path's functions of their ESTree node count plus 32). Measured under the pinned
  Node, each chain ending in `push(...)` of 65 536 elements: chains of 1-, 200-,
  1000- and 3000-parameter frames and of 200-local frames all run up to weight
  about 60 000; 200-parameter frames fail at 78 000 (the review's 601-function
  chain of 200-parameter frames, weight 263 309, fails). The bound is a quarter of
  the smallest failing weight. Syntax nested deeper than 200 nodes is rejected
  too (Acorn and V8's parser recurse on it; `nest 2700` fails in `node --check`). Loops are bounded by fuel (`FUEL` against an
  oracle `TIMEOUT` is dropped).
- **Long loops** exceed the harness fuel: `hooks.FUEL` is 100 000, as in Python's
  harness, and a loop iteration costs one unit, so a case whose loop runs about
  100 000 times or more ends `FUEL` in Lean while Node prints its value. The gate
  reports that as a divergence (loud, never dropped); conformance cases stay below
  it. Measured: `while (i < n) i = i + 1` agrees at `n = 99 990` and diverges
  (`OK 100001` against `FUEL`) at `n = 100 001`. A proof chooses its own fuel.
- **Spread** only in `push(...xs)`; an argument list beyond 65 536 elements is
  `RESOURCE` (V8 throws `RangeError` near 125 000 at top level, earlier deeper in
  the stack), dropped against a value or `EXC RangeError`.
- **Coercions** (`null + 1`, `true < 2`, `-null`, `xs[[0]]`, `Math.min(true)`,
  `xs.slice(null)`, `x++` on a non-Number) are frontend rejections. The frontend
  types every expression over the kinds `undefined`, `null`, boolean, Number,
  array (`Frontend/jstypes.py`; `null`/`undefined` narrowed by `===`/`!==` tests)
  and rejects a program in which an operand of `+ - < <= > >=` or unary `-`, a
  `Math.min` argument, an array index or a `slice` bound is not statically a
  Number (`undefined` allowed for a `slice` bound), or an indexed value is not
  statically an array (`(1)[k]` converts `k` with ToPropertyKey, which can throw
  or overflow the stack; not modelled). Each function's parameter
  kinds are inferred from its uses (its signature, `Func.sig`); calls between
  translated functions are checked against it, and `Js.run` refuses (`stuck`) a
  call from outside whose arguments lie outside it. Array elements are untyped,
  so `xs[0] + 1` is rejected. The interpreter's `stuck` at a coercion remains as
  a second line of defence.
- **Arguments and results** cross as trees (`Js.Obj`): no aliasing among a call's
  arguments. Case arguments are JSON with safe integers only and
  `{"undefined": true}` for `undefined`; `undefined` and `null` stay distinct in
  the outcome format.

## Gaps (not in the first slice)

Strings (except an error constructor's literal argument), objects, closures and
function values, classes, `this`, `try`/`catch`, `for-of`/`for-in`, `switch`,
`do-while`, labels, `var`, element and `length` assignment, holes, methods other
than `slice`/`concat`/`push`/`Math.min`, `??`, optional chaining, generators,
async, modules. No generator, mutants or trusted suite yet (test262 is pinned in
`oracle.toml`; `lang_gates` skips the absent steps by name).
