# What `py2lhl.py` accepts

The frontend policy (`AGENTS.md`, policy 1, "Fail-closed"): every Python construct
is either **rejected** with a reason or **modelled correctly**, where correct means
agreement with the pinned CPython (`../oracle.toml`) on every conformance program.
This table classifies every concrete node class of the pinned interpreter's `ast`
module. `tools/pyfeatures_test.py` checks it against `ast` and against `NODES` in
`py2lhl.py`, which `Translator.check` enforces on every node of the input (any kind
not in `NODES`, or `rejected`, stops the translation).

Verdicts:

- **modelled**: translated; its meaning is the Lean semantics' (`../Semantics/Interp.lean`).
- **structural**: no semantic content (contexts, the module wrapper).
- **pattern**: admitted only in the form stated; any other form is rejected.
- **rejected**: refused, with the reason.

Evidence: **HW** `Conformance/handwritten/<name>.py`, run by `tools/pydifftest.py`
against CPython and the interpreter, case by case; **R**
`Conformance/reject/<name>.py`, rejected for its `# expect-reject:` reason; **TS**
the closed assertions of the trusted suite (CPython `Lib/test` at v3.12.16,
`tools/pysuite.py`); **G** the generated corpus (`Conformance/generators/genpy.py`,
dev seeds in `ci/check.sh`; held-out fifths not run); **M** `tools/pymutate.py`,
mutants of the rules killed by HW and G.

## Name resolution (static, sound for the slice)

A name bound anywhere in a function (parameter, assignment target, `+=` target)
is a local slot for the whole body; reading it before its binding raises
`UnboundLocalError` (HW frames, control unbound). Any other name must be a module
function in callee position, `len`/`min` in callee position, or a builtin
exception class after `raise`. Because module-level code is only `def`s, globals
are never rebound, a local shadowing one of those names is rejected, and a module
function named like a builtin of the slice or a builtin exception is rejected
(R shadow_exception, shadow_len), the static resolution is the dynamic one.

## Values

`None`, `bool`, `int` (unbounded), `str`, `tuple`, `list` (heap objects with
identity). `bool` is an `int` in arithmetic, ordering and equality (M bool-not-int).
Arguments to translated functions are trees (`Py.Obj`): no aliasing among
arguments; aliasing created inside the function is modelled by the heap.

## Limits of the slice (what the semantics does not say)

- **Exception messages** are not modelled: an outcome is the exception's class.
- **`is` on `int`, `str` or `tuple`** is `stuck`, a loud refusal that the
  drivers report as a divergence: CPython's answer depends on its small-int cache,
  interning and constant folding. `is` on `None`, `bool` and lists is modelled.
  A proof over a program that reaches such an `is` cannot go through, since it
  must show the run ends in a value or an exception.
- **Call depth** is modelled: the called function is depth 1 and a call at depth
  901 raises `RecursionError` (`Py.callDepthLimit`; the oracle sets CPython's
  recursion limit to match, `oracle.py` `CALL_DEPTH`).
- **Resources.** A loop that does not end is `outOfFuel`; a repetition result
  longer than `seqLimit` (2^24 elements) is `resource`, where CPython gives a
  value or a `MemoryError` depending on the machine. The drivers discard a case
  only when both sides fail to decide it alike: `resource` against a MemoryError
  or a value, `outOfFuel` against an oracle timeout (10 s per case). The oracle
  runs under a 4 GiB address-space cap. The 64-bit `Py_ssize_t` limits are
  modelled exactly: `OverflowError` for counts and indices that do not fit, and
  `MemoryError` or `OverflowError` for results longer than `PY_SSIZE_T_MAX`.
- **Compile-time errors.** The frontend compiles the program with CPython first,
  so anything CPython refuses (`break` outside a loop, duplicate parameters) is
  refused with CPython's message.
- **Not in the slice** (rejected by the frontend, `reject/`): floats, dicts,
  sets, `for` loops, comprehensions, methods and attributes, classes, `try`,
  `global`, keyword arguments, default arguments, closures, generators,
  `//`, `%`, `**` and the bitwise operators.
- **Arguments** enter as trees (`Py.Obj`): no two arguments alias. Aliasing
  created inside the function is modelled by the heap.

## Nodes

| Node | Verdict | Form, reason or evidence |
|---|---|---|
| `Add` | modelled | int, str, tuple, list (HW ints, sequences, aliasing) |
| `And` | modelled | HW |
| `Assign` | modelled | one target; a name or a tuple/list pattern of names (HW sequences unpack, nested; R chained_assign, subscript_store, starred_target) |
| `AugAssign` | pattern | `name += e` only: list extends in place, else rebinding `+` (HW aliasing; R aug_sub) |
| `BinOp` | modelled | HW ints, sequences ops, rep |
| `BoolOp` | modelled | returns an operand, short-circuits (HW control truth) |
| `Break` | modelled | HW control count |
| `Call` | pattern | of a module function (positional) or a builtin `len`/`min` (HW sequences ln, mn1-3; frames; R kwargs, unknown_builtin) |
| `Compare` | modelled | one operator only (HW ints, sequences order, equality; R chained_cmp) |
| `Constant` | modelled | None, bool, int, str (R float_const, bytes_const) |
| `Continue` | modelled | HW control count |
| `Eq` | modelled | HW equality |
| `Expr` | modelled | HW control (docstring, call for effect) |
| `FunctionDef` | pattern | module-level only, plain positional parameters, no decorators or annotations (HW all; R nested_def, decorator, default_param, star_args, annot, dup_def) |
| `Gt` | modelled | HW sequences order |
| `GtE` | modelled | HW sequences order |
| `If` | modelled | HW control |
| `IfExp` | modelled | HW control truth, pager_shapes |
| `Is` | modelled | None, bool, list identity; `is` on int/str/tuple is stuck (HW aliasing nones, iadd) |
| `IsNot` | modelled | HW aliasing nones, pager_shapes |
| `List` | modelled | display, and as an assignment pattern (HW) |
| `Load` | structural | expression context |
| `Lt` | modelled | HW ints, sequences order |
| `LtE` | modelled | HW sequences order |
| `Module` | structural | module body is only `def`s and an optional docstring (R module_stmt) |
| `Mult` | modelled | int, and sequence repetition either side (HW ints, sequences rep) |
| `Name` | modelled | a local, or a callee / exception class in its position (R global_read, func_as_value, shadow_builtin) |
| `Not` | modelled | HW control truth |
| `NotEq` | modelled | HW equality |
| `Or` | modelled | HW |
| `Pass` | modelled | HW |
| `Raise` | pattern | `raise E(args)` / `raise E` for E in ValueError, TypeError, IndexError (HW control raises; R custom_exc, raise_from) |
| `Return` | modelled | HW control (early, noret) |
| `Slice` | pattern | no step, inside Subscript (R slice_step) |
| `Store` | structural | expression context |
| `Sub` | modelled | int only (HW ints) |
| `Subscript` | modelled | index or slice, Load only (HW sequences idx, sl) |
| `Tuple` | modelled | display, and as an assignment pattern (HW) |
| `UAdd` | modelled | HW ints |
| `USub` | modelled | HW ints |
| `UnaryOp` | modelled | HW ints, control |
| `While` | modelled | no `else` (HW control count, recurse; R while_else) |
| `arg` | pattern | inside FunctionDef only (R annot) |
| `arguments` | pattern | inside FunctionDef only (R default_param, star_args) |
| `AnnAssign` | rejected | annotated assignment |
| `Assert` | rejected | assert |
| `AsyncFor` | rejected | async for |
| `AsyncFunctionDef` | rejected | async functions |
| `AsyncWith` | rejected | async with |
| `Attribute` | rejected | attribute access (methods, modules) |
| `AugLoad` | rejected | deprecated node |
| `AugStore` | rejected | deprecated node |
| `Await` | rejected | await |
| `BitAnd` | rejected | & |
| `BitOr` | rejected | | |
| `BitXor` | rejected | ^ |
| `ClassDef` | rejected | classes |
| `Del` | rejected | del |
| `Delete` | rejected | del |
| `Dict` | rejected | dict displays |
| `DictComp` | rejected | comprehensions |
| `Div` | rejected | true division (float) |
| `ExceptHandler` | rejected | try |
| `Expression` | rejected | not a module |
| `ExtSlice` | rejected | deprecated node |
| `FloorDiv` | rejected | floor division |
| `For` | rejected | for loops |
| `FormattedValue` | rejected | f-strings |
| `FunctionType` | rejected | not a module |
| `GeneratorExp` | rejected | generator expressions |
| `Global` | rejected | global |
| `Import` | rejected | import |
| `ImportFrom` | rejected | import |
| `In` | rejected | in |
| `Index` | rejected | deprecated node |
| `Interactive` | rejected | not a module |
| `Invert` | rejected | ~ |
| `JoinedStr` | rejected | f-strings |
| `LShift` | rejected | << |
| `Lambda` | rejected | lambda |
| `ListComp` | rejected | comprehensions |
| `MatMult` | rejected | @ |
| `Match` | rejected | match |
| `MatchAs` | rejected | match |
| `MatchClass` | rejected | match |
| `MatchMapping` | rejected | match |
| `MatchOr` | rejected | match |
| `MatchSequence` | rejected | match |
| `MatchSingleton` | rejected | match |
| `MatchStar` | rejected | match |
| `MatchValue` | rejected | match |
| `Mod` | rejected | % |
| `NamedExpr` | rejected | the walrus operator |
| `Nonlocal` | rejected | nonlocal |
| `NotIn` | rejected | not in |
| `Param` | rejected | deprecated node |
| `ParamSpec` | rejected | type parameters |
| `Pow` | rejected | ** |
| `RShift` | rejected | >> |
| `Set` | rejected | set displays |
| `SetComp` | rejected | comprehensions |
| `Starred` | rejected | starred expressions |
| `Suite` | rejected | deprecated node |
| `Try` | rejected | try |
| `TryStar` | rejected | try/except* |
| `TypeAlias` | rejected | type aliases |
| `TypeIgnore` | rejected | type comments |
| `TypeVar` | rejected | type parameters |
| `TypeVarTuple` | rejected | type parameters |
| `With` | rejected | with |
| `Yield` | rejected | generators |
| `YieldFrom` | rejected | generators |
| `_ast_Ellipsis` | rejected | deprecated node |
| `alias` | rejected | import |
| `comprehension` | rejected | comprehensions |
| `keyword` | rejected | keyword arguments |
| `match_case` | rejected | match |
| `withitem` | rejected | with |
