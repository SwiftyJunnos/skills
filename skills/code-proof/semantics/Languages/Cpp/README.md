# Cpp

A basic slice of ISO C++20, about the depth of `Languages/C` plus function
templates. It is tested like a compiler: every accepted
program's cases agree with the pinned clang++, and everything outside the slice is
a frontend rejection with a reason (fail-closed).

## The parts

| Part | Is |
|---|---|
| `oracle.toml` | the pin: clang++ 21.1.0, `-x c++ -std=c++20 -fsigned-char -fstrict-flex-arrays=3 -pedantic-errors -Werror=return-type -Werror=unsequenced`, target x86_64-linux-gnu, modes O0 / O2 / sanitized O0, the oracle's whole environment |
| Semantics | **the core interpreter, unchanged** (`Core/`, namespace `Cxx`); `Lib/Std.lean` the Cpp library table (`cpp::abort`); `Semantics/Run.lean` converts case arguments to values by the parameter types (`Cpp.runCase`) |
| `Frontend/cpp2lhl.py` | the translator on clang++'s JSON AST, compile first, fail-closed; `kinds.py` + `FEATURES.md` the classification of the pinned clang++'s whole AST; `toolchain.py` finds and checks the compiler |
| `Conformance/oracle/hooks.py` | the plug-in of `tools/langdriver.py` and `tools/langmutate.py` (the oracle harness, the Lean case line, agreement) |
| `Conformance/handwritten/`, `reject/` | programs with `// lhl-case:` lines; near misses with `// expect-reject:` |
| `Conformance/features_test.py` | the classification is complete and matches the frontend; every rejection is for its reason; harness overload dispatch and pin checks |
| `Conformance/mutants.py` | mutants of the core interpreter rules Cpp relies on, the library/runner, and `cpp2lhl.py`, run under `ci/check.sh --full Cpp` |
| `Tests/Run.lean` | unit tests (`#guard`, and `decide +kernel` runs) against the pinned clang++'s results |
| `tools/Harness/Cpp.lean` | renders Lean outcomes as the oracle prints them |

## Scope

The first slice:

- **Fixed-width integers and `bool`**: `int8_t`, `uint8_t`, `int16_t`,
  `uint16_t`, `int32_t`, `uint32_t`, `int64_t`, `uint64_t` (from
  `<cstdint>` / `<stdint.h>`), `size_t`, `ptrdiff_t` (from `<cstddef>`),
  and the built-in integer types (`signed char`, `unsigned char`, `char`
  signed by `-fsigned-char`, `short`, `unsigned short`, `int`,
  `unsigned int`, `long`, `unsigned long`, `long long`,
  `unsigned long long`) plus `bool` (`true`/`false`). C++20 two's-complement
  arithmetic: signed overflow, division/remainder by zero, `MIN / -1`,
  `MIN % -1`, negation overflow, and shifts by a count outside `0..N-1` are
  `ub`; `<<` wraps modulo 2^N and `>>` of a negative value is arithmetic
  (`Core/Int.lean`); unsigned arithmetic wraps; integral conversions wrap
  modulo 2^N (`[conv.integral]`). Compound assignments and `++`/`--` on
  narrow integer types promote to `int` (`i32`) and convert back, matching
  clang++'s `computeLHSType` and C++20 integral promotion rules.
- **Lvalue references to locals and parameters**:
  - Local references (`T& r = x;`, `const T& r = x;`) bound to a variable,
    a struct field, a constant-indexed in-bounds array element, or another
    local reference: translated as compile-time aliases to the underlying
    `Place`. References to dynamically indexed elements, out-of-bounds
    elements, or temporaries are rejected.
  - Reference parameters (`T& p`, `const T& p`): non-const reference
    parameters use copy-in / copy-out (the callee returns a `$out` record
    carrying the return value and updated reference values; the caller unpacks
    them into the argument places). Calls with aliased reference arguments
    (two non-const reference arguments sharing a root variable, a `const` and
    non-const reference sharing a root, an array index sharing a root with a
    non-const reference argument, or an assignment target sharing a root with
    a non-const reference argument) are rejected. Calls with non-const
    reference parameters are admitted only at statement level or as the sole
    initializer/RHS of a variable or assignment. Reference return types and
    reference fields are rejected.
- **Aggregate structs**: `struct S { ... };` (trivial aggregate POD structs
  with public data members only; no user-declared constructors, destructors,
  methods, base classes, access specifiers, default member initializers,
  nested struct definitions, empty structs, or bit-fields), aggregate
  initialization (`S{...}`, `S = {...}`, `S{}`), trivial copy/move
  construction and implicit copy assignment (`operator=`), and member access
  (`s.f`).
- **Fixed-size arrays**: `T a[N]` (1..4096 elements, object size at most
  64 KiB) as locals and struct fields, indexed by `a[i]` with bounds checking
  on both reads and writes (`ub` outside `0..N-1`).
- **Namespaces**: named namespaces (`namespace ns { ... }`, nested
  `namespace a::b { ... }`), with qualified lookup for functions and structs.
  Anonymous namespaces, inline namespaces, and `using` declarations/directives
  are rejected.
- **Function overloading**: resolved by clang++; the frontend keys each
  function by its AST declaration (`referencedDecl`, linking forward
  declarations through `previousDecl`), assigning each overload a unique
  deterministic Lean function name (`qname(param_types)`).
- **C-like control flow**: blocks, local declarations (with initializer, not
  referencing the variable itself), `if`/`else`, `while`, `do`-`while`, `for`,
  `break`, `continue`, `return`, `;`, `? :`, `&&`, `||`, `!`, comparisons,
  arithmetic/bitwise operators, compound assignments, `++`/`--` as statements,
  `static_cast` and C-style casts between admitted scalar types, and
  `std::abort()` / `abort()` (`<cstdlib>`).

The second slice adds:

- **Character literals** (`handwritten/chars.cpp`): one plain character or a
  simple escape (`\n \t \v \b \r \f \a \0 \\ \' \" \?`), of type `char`
  (`i8`, signed by the pin), the raw token checked to denote clang's value.
  Prefixed (`u8'a'`, `L'a'`), multi-character, octal and hex escapes, digit
  separators and string literals are rejected (`reject/char_*.cpp`,
  `digit_separator.cpp`, `string_literal.cpp`).
- **Type aliases** (`handwritten/aliases.cpp`, `aliases_shadowed.cpp`):
  `typedef` and `using` at namespace and block scope naming an integer type,
  `bool`, an enum, a struct or a constant-length array of these (also through
  other aliases). clang's types carry the desugaring; a function type's and an
  array element's string keep a namespace-scope alias's name, which the
  frontend resolves from the function's namespace outward. Aliases of
  reference, pointer and function types, alias templates, and aliases named
  like a standard integer type (`ns::size_t`: the frontend reads those names as
  the pinned typedefs), and a block-scope alias shadowing a namespace-scope
  type (its name in `V[2]` would be read as the outer one) are rejected (`reject/alias_*.cpp`, `typedef_decl.cpp`,
  `using_alias.cpp`); `using` declarations and directives stay rejected.
- **Constants of static storage duration** (`handwritten/constants.cpp`):
  `const` and `constexpr` objects at namespace scope (`static` or not) and
  `static const` / `static constexpr` objects in blocks, of integer, `bool`,
  enum, struct or array types: scalars and lookup tables. The initializer must
  be a constant the frontend folds as clang does (literals, enumerators, other
  scalar constants, integral and `bool` conversions modulo 2^N, C++20 `<<`
  modulo 2^N, arithmetic, comparisons, `&&`, `||`, `?:`; omitted aggregate
  members zero); one that would be undefined at run time (signed overflow,
  division by zero, a shift count outside the width) is rejected, as is a
  dynamic initializer (`reject/global_const_*.cpp`, `global_dynamic_init.cpp`).
  Such an object is constant-initialized before any function runs and never
  written, so it is a value of the translation (`def gvN : Val`, read with
  `.lit`), found by its declaration: block-scope tables of the same name in
  different blocks or functions are different objects. Indexing a table outside
  its length is `ub` (the sanitized build reports it). `constexpr` locals are
  ordinary `const` locals (a `constexpr` reference is rejected); mutable
  globals, non-`const` `static` locals, `extern`, `thread_local` and `inline`
  variables stay rejected (`reject/global_*.cpp`, `static_local.cpp`).
- **Enumerations** (`handwritten/enums.cpp`): `enum` and `enum class` at
  namespace scope, named or anonymous, with or without a fixed underlying type
  (any integer type; `enum class` is `int` by default). An enum type is its
  underlying integer type tagged with its name (overloads on enum types get
  distinct keys); the enumerators are clang's constant values. Without a fixed
  type the underlying type is the pinned clang's, `int` if a constant is
  negative, else `unsigned int`, and the values are `bmin..bmax`, the smallest
  two's-complement bit range holding every constant (`[dcl.enum]/8`).
  Conversions are clang's casts: an unscoped enum promotes (`IntegralCast`),
  a scoped one converts only by `static_cast`; a conversion into an enum with a
  fixed type is an integral conversion (wraps); into one without, a value outside
  `bmin..bmax` is undefined (`[expr.static.cast]/10`) and no sanitizer reports
  it at the conversion, so only a constant inside the range is admitted, in a
  function and in a constant initializer alike (`reject/enum_conv_*.cpp`,
  `enum_const_*.cpp`, `enum_nonconst_conv.cpp`). A case argument of an
  enum type is read inside the enum's values (`hooks.check_arg`); one of an
  anonymous enum (reached through a template's deduced type) has no C++ name
  for the harness and is refused (`hooks.anonymous_enum`). Rejected: an
  enum in a block or a struct, an opaque declaration, an empty enum, a `bool`
  underlying type, constants outside `int`/`unsigned int` without a fixed type,
  `using enum` (`reject/enum_*.cpp`).
- **switch** (`handwritten/switch.cpp`), lowered as `Languages/C` lowers it,
  without a core change: the condition (after clang's promotion) is evaluated
  once into a fresh local, the entry index (the first item whose case constant
  equals it, else `default:`, else past the end) into another, and a loop that
  runs once executes each top-level item of the body from the entry on, so
  fallthrough is the order of the items and `break` is the core's `brk`. A
  `continue` in the body sets a flag and breaks out; the flag continues the
  enclosing loop after the switch. `[[fallthrough]];` is an empty statement.
  Labels must be directly on the body's top-level statements, and a
  declaration before a label is rejected (`reject/switch_*.cpp`); a switch with
  an init statement, case ranges (a GNU extension, not compiled under
  `-pedantic-errors`) and other statement attributes are rejected. A switch on
  an enum covering every enumerator without `default` lets a non-`void`
  function fall off its end for another value: undefined, and the sanitized
  build reports it (`-fsanitize=return`), as the core's `fallOffEnd` does
  (`switch.cpp` `level_code [3]`).
- **Range-based for** (`handwritten/range_for.cpp`) over a declared array of
  `N` elements: `for (i = 0; i < N; i++) { T x = a[i]; body }` with a fresh
  index, by value, or with the loop variable an alias of `a[i]` (`const T&`,
  `T&`), as the reference to `*__begin` is. The range is bound once, as
  `auto&& __range = a;`: a local or parameter place without a dynamic index, or
  a constant object, copied once (it never changes). The loop variable must
  have the element type. An init statement, a range through a dynamic index or
  a temporary, and a converting loop variable are rejected
  (`reject/range_for*.cpp`).
- **Default arguments** (`handwritten/default_args.cpp`) of value parameters,
  at every call that omits them: clang materialises the parameter's initializer
  there (`CXXDefaultArgExpr`), and it is evaluated there, each time (a default
  that aborts runs only when used); defaults added by a later declaration and
  defaults beside non-const reference parameters too. A default on a reference
  parameter is rejected (`reject/default_arg.cpp`).
- **Function templates** (`handwritten/templates.cpp`,
  `template_values.cpp`): the pattern is not translated; each specialization
  clang instantiates is an ordinary function, keyed by its template arguments
  (`twice<i32>`, `add_n<i32,5>`, `flip<true>`, with the parameter types
  appended when two keys collide, as overloads), and checked
  like any function (its body is clang's instantiation: substituted types,
  non-type arguments as literals). Template arguments are types of the slice or
  integer and `bool` values, a value read at its parameter's type (clang's dump
  gives its bits sign-extended: `true` is -1, a `uint32_t` maximum is -1); deduced and explicit arguments, default template
  arguments, templates in namespaces and templates beside overloads are
  admitted. Variadic templates, template template parameters, non-type
  parameters of other types, explicit specializations, `constexpr` templates,
  `if constexpr`, recursion through templates and alias templates are rejected
  (`reject/template_*.cpp`, `if_constexpr.cpp`).

## Outcomes

One line per case (`tools/README.md`, "The outcome format"):

| Line | Oracle | Lean |
|---|---|---|
| `OK <value>` | exit 0 and the harness's one line | the call returned |
| `EXC abort` | death by SIGABRT, from `std::abort()` | `Abrupt.fault "abort"` (`cpp::abort`) |
| `EXC ub [O0=..\|O2=..\|san=EXC ub]` | a report of undefined behaviour (sanitized build); the note in brackets is every build's outcome | `Abrupt.ub` (`EXC ub`); the note is not compared |
| `MODES O0=..\|O2=..\|san=..` | the three builds disagree and the sanitized build reported no undefined behaviour | never: a divergence, surfaced |
| `TIMEOUT`, `CRASH <how>` | timeout; any other signal or exit | never (`FUEL` vs `TIMEOUT` is the only discard) |

Values: integers in decimal (an enum as its underlying integer, a `char` as
its code), `bool` as `True`/`False`, a struct as
`(f1,f2)`, an array as `[a,b]`, `void` as `None`. Case arguments are JSON
read at the parameter types: an integer inside the parameter's range (an
enum's values, `static_cast` to the enum by the harness),
`true`/`false` for `bool`, a list of fields for a struct, or a list of at
most `N` elements for an array (the rest zero-filled).

Because `tools/langdriver.py` matches `// lhl-case: FUNC ARGS_JSON` with
`FUNC` matching `[\w.]+`, conformance files test overloaded functions,
namespaced functions, template specializations, and functions with non-const
reference parameters through a plain top-level wrapper function (`handwritten/overloads.cpp`,
`handwritten/namespaces.cpp`, `handwritten/refs_param.cpp`). When
`hooks.harness` is called directly with a mangled overload key (such as
`combine(i32,i32)`), it emits a call to `sig["qname"]` with arguments
declared at their exact parameter types, so clang++ resolves the intended
overload; an ambiguous bare overloaded name is rejected with a `ValueError`.

### Deciding undefined behaviour

The sanitized build is `-O0` with
`-fsanitize=undefined,address,array-bounds -fno-sanitize-recover=all` and
`-fstrict-flex-arrays=3`; sanitizer reports go to files under a directory the
harness owns (`ASAN_OPTIONS`/`UBSAN_OPTIONS` `log_path`). Every kind of
undefined behaviour reachable in the first slice is one the sanitizers catch
(signed overflow, division/remainder by zero or `MIN / -1`, negation
overflow, invalid shift counts, and out-of-bounds array reads/writes). The
kinds sanitizers cannot see reliably (uninitialized reads, unsequenced side
effects, dangling pointers, aliasing) are rejected by the frontend.

Positive sanitizer evidence decides: when `san` reports undefined behaviour,
the oracle outcome is `EXC ub [...]` regardless of what `O0` and `O2` did,
and `hooks.split_outcome` compares only `EXC ub` against Lean. When `san`
reports nothing, any disagreement among `O0`, `O2`, and `san` is `MODES` (a
divergence). Any sanitizer report outside `hooks.ASAN_UB` and UBSan runtime
errors (e.g. stack overflow or SEGV) is a harness error, never `EXC ub`.

## Limits and bounds

- **Arrays and objects**: constant length `1..4096` (`MAX_ARRAY_LEN`), no
  multidimensional arrays, and no object over 64 KiB (`MAX_TYPE_BYTES`).
  Boundary evidence: `handwritten/bounds.cpp` (`int32_t a[4096]`, index 4095
  and 4096), `reject/array_too_long.cpp` (4097), `reject/struct_too_big.cpp`
  (65 540 bytes), `reject/multidim_array.cpp`.
- **Stack and recursion**: no recursion (cycles in the call graph are
  rejected: `reject/recursion.cpp`). Call chains are at most 64 deep
  (`MAX_CALL_DEPTH`), and the frame weights of a chain sum to at most 2 MiB
  (`STACK_BUDGET`), against the oracle's 8 MiB stack (`RLIMIT_STACK`,
  `oracle.toml stack_bytes`). Each frame's weight over-estimates its size:
  `4 * (locals + params + ret + call_temps) + 64 * (nlocals + nparams + ncalls) + 512`.
- **Types**: nested at most 64 deep (`MAX_TYPE_DEPTH`) and at most 200
  structs (`MAX_STRUCTS`). `Cpp.runCase` converts arguments with fuel
  `Cpp.typeFuel = 100` (`Semantics/Run.lean`), which `features_test.py`
  checks is at least `MAX_TYPE_DEPTH`.
- **Fuel**: `hooks.FUEL = 1_000_000` bounds evaluation nesting depth; each
  loop iteration consumes one unit. `FUEL` vs `TIMEOUT` is the only
  discarded mismatch; `FUEL` vs a value is a divergence (`DIVERGENCES.md`).
  Conformance cases stay below the fuel limit; proofs choose their own fuel.
- **Size**: at most 200 functions (`MAX_FUNCS`; each template specialization
  counts), 200 structs (`MAX_STRUCTS`), 200 constant objects (`MAX_GLOBALS`),
  256 locals per function (`MAX_LOCALS`; a switch takes three fresh locals and a
  range-based for one or two), AST depth 200 (`MAX_DEPTH`), lists
  of 4000 (`MAX_LIST`), 100 000 AST nodes (`MAX_NODES`), and 200 000 bytes
  of source (`MAX_BYTES`).
- **Evaluation order**: side effects (`=`, compound assignment, `++`/`--`,
  and calls with non-const reference parameters) are admitted only at
  statement level. Unsequenced operands containing more than one call, or a
  call beside an operation that may fail (signed/shift/div arithmetic,
  dynamic array index), are rejected (`reject/unsequenced_calls.cpp`,
  `reject/unsequenced_call_risky.cpp`). `&&`, `||`, `?:`, and statements
  sequence their operands.
- **Names and preprocessing**: ASCII source only, no control characters
  other than tab and newline, no trigraphs, digraph `%:`, line splices, or
  comments on directive lines. Only `#include` of `<cstdint>`, `<stdint.h>`,
  `<cstdlib>`, `<stdlib.h>`, `<climits>`, `<limits.h>`, `<cstddef>`,
  `<stddef.h>` and object-like `#define` macros (which the harness `#undef`s
  before its own `#include`s) are admitted. Identifiers cannot start with
  `_`, contain `__`, or name `main`, `lhl_*`, `std` (at file scope), or any
  macro defined by the harness's standard headers.

## Gaps outside the slice

Everything outside the slice is rejected fail-closed by `cpp2lhl.py`
(every AST node, cast, and operator of clang++ 21.1.0 is classified in
`Frontend/FEATURES.md`):

- **Language features not yet modelled**: non-trivial classes, member
  functions, constructors/destructors, inheritance, `virtual`, class
  templates, variadic templates, explicit specializations, exceptions
  (`try`/`catch`/`throw`), lambdas, pointers and pointer arithmetic, rvalue
  references and move semantics, `auto`, `decltype`, `constexpr`/`consteval`
  functions, `if constexpr`, `union`, `using` declarations and directives,
  `goto`, mutable globals, non-`const` `static` locals, `inline` functions and
  variables, floating-point types, string literals, `new`/`delete`, and
  recursion.
- **Standard library**: only `<cstdint>`, `<cstdlib>` (`std::abort`/`abort`),
  `<climits>`, and `<cstddef>` are admitted; containers (`std::vector`,
  `std::string`, etc.) and I/O (`<iostream>`) are rejected.
- **Conformance suites**: no random generator (`Conformance/generators/gen.py`)
  or external trusted suite (`Conformance/suite.py`) yet; `ci/check.sh`
  reports both steps as `SKIPPED` until added.
