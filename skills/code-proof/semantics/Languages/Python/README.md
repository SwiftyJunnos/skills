# Python

| Part | Content |
|---|---|
| `Semantics/` | the Python slice's values (`Value`: heap-allocated lists), syntax (`Syntax`) and interpreter (`Interp`) |
| `Proofs/` | symbolic execution (`Sym`), fuel monotonicity (`Mono`), argument trees to heap values and back (`Obj`) |
| `Tests/` | unit tests of the interpreter's helpers against CPython's results |
| `Frontend/` | `py2lhl.py` (CPython's `ast` to the slice's syntax, fail-closed) and its classification `FEATURES.md` |
| `Conformance/` | `handwritten/`, `reject/`, `generators/genpy.py`, `oracle/` |

## Why the interpreter is not `Core/`

`Core/` is the C++ slice's interpreter (namespace `Cxx`), shared with Rust. Python
does not fit it without changing it:

- **Values.** Python lists are mutable objects with identity: `ys = xs; ys += [1]`
  changes `xs`. `Core.Val` is a tree with value semantics and no heap, which is
  right for C++ and Rust values but would have to grow a heap, and every C++
  proof over `St` with it.
- **Integers.** Python's are unbounded; `Core`'s carry a kind and its range, and
  overflow is undefined behaviour.
- **Outcomes.** Python has no undefined behaviour and raises typed exceptions
  where C++ is undefined; `Core.Abrupt` has `ub` and C++'s exception model.
- **Dynamic typing.** Truthiness, `bool` as an `int`, comparisons across types,
  and sequence operations on whatever value arrives belong in every rule.

So `Languages/Python/Semantics/` holds a separate interpreter, built the same way
(executable, structurally recursive on fuel, a refutation is a computation) and
using the same machinery for conformance (`tools/results.py`, the CI gates).
`Core/` and the other languages do not depend on it. Merging the two cores (a
shared heap and outcome type, with C++ and Python as instances) is possible
later, but needs a reason beyond Python itself.

## Oracle

`oracle.toml` pins CPython 3.12.16 on x86_64-linux-gnu, with `PYTHONHASHSEED=0` and
no `-O`. `Conformance/oracle/oracle.py` checks the interpreter it runs under: its
version must be one of `builds`, and a build that names its git commit must name
`upstream_commit` (a build from the release tarball, as `actions/setup-python`
installs, names none). `$LEANSEM_PYTHON` names the interpreter the drivers use
(default `python3`).

## Frontend CLI

```sh
Languages/Python/Frontend/py2lhl.py --src FILE.py --module NS [--func NAME ...] > out.lean
Languages/Python/Frontend/py2lhl.py --src FILE.py --report-all [--json] [--func NAME ...]
```

Normal translation requires a pinned interpreter from `oracle.toml` and emits a
Lean module for all module-level functions (or the `--func` reach set);
module-wide checks (`Translator.__init__`) still run over the whole module body.

`--report-all` collects every rejection across the module and requested
functions in one pass without emitting Lean. It skips the `oracle.toml`
interpreter-version gate and reports both the running and pinned builds. Its
`translates` result agrees with whether normal translation succeeds for the same
`--func` roots.

Exit codes:

- `0`: translation succeeded (normal mode) or `translates` is `true` (`--report-all`)
- `3`: deliberate rejection (normal mode prints `REJECT <reason>` to stderr;
  `--report-all` emits the report with `translates: false`)
- `2`: CLI usage error (`argparse`)
- `1`: internal frontend error (unhandled exception with traceback)

`--report-all --json` schema:

- `file` (`str`): basename of `--src`
- `interpreter`: `{"running": str, "pinned": list[str], "is_pinned": bool}`
- `translates` (`bool`): `true` iff normal translation succeeds for the requested roots
- `module_rejections` (`list[Rejection]`): module-level rejections, plus
  module-wide `__init__`/compile rejections from functions outside the `--func`
  reach set
- `functions` (`list[FunctionReport]`): `{"name": str, "line": int, "translates": bool, "rejections": list[Rejection]}`
- `totals`: `{"functions_translating": int, "functions_total": int, "module_rejections": int, "function_rejections": int, "distinct_constructs": list[str]}`
- `Rejection`: `{"line": int | null, "construct": str, "reason": str}`, where
  `construct` is a stable AST node or category name (e.g. `FloorDiv`, `Call`)
  and `reason` is the human-readable message.

## Drivers

`tools/pydifftest.py` (handwritten, rejection and generated programs),
`tools/pysuite.py` (CPython's `Lib/test`, selected modules: the oracle passes them,
and their closed assertions agree), `tools/pyfeatures_test.py` (the `ast`
classification), `tools/pymutate.py` (mutants of the interpreter and frontend). All
read and write the results store.
