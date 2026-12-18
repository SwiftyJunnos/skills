# C

A first, basic slice of ISO C17. It is tested like a compiler: every accepted
program's cases agree with the pinned clang, and everything outside the slice is a
frontend rejection with a reason (fail-closed).

## The parts

| Part | Is |
|---|---|
| `oracle.toml` | the pin: clang 21.1.0, `-x c -std=c17 -fsigned-char -fstrict-flex-arrays=3 -pedantic-errors -Werror=return-type -Werror=unsequenced`, target x86_64-linux-gnu, modes O0 / O2 / sanitized O0, the oracle's whole environment |
| Semantics | **the core interpreter, unchanged** (`Core/`, namespace `Cxx`; out-parameters are the frontend's copy-in/copy-out, below); `Lib/Std.lean` the C library table (`c::abort`, `c::shl`, `c::clz`/`c::ctz` for `__builtin_clz*`/`__builtin_ctz*`, and `c::uget`/`c::uset`/`c::uidx` for union object representations); `Semantics/Run.lean` converts case arguments to values by the parameter types (`C.runCase`) |
| `Frontend/c2lhl.py` | the translator on clang's JSON AST, compile first, fail-closed; `kinds.py` + `FEATURES.md` the classification of the pinned clang's whole AST; `toolchain.py` finds and checks the compiler |
| `Conformance/oracle/hooks.py` | the plug-in of `tools/langdriver.py` (the oracle harness, the Lean case line, agreement) |
| `Conformance/handwritten/`, `reject/` | programs with `// lhl-case:` lines; near misses with `// expect-reject:` |
| `Conformance/features_test.py` | the classification is complete and matches the frontend; every rejection is for its reason |
| `Tests/Run.lean` | unit tests (`#guard`, and `decide +kernel` runs) against the pinned clang's results |
| `tools/Harness/C.lean` | renders Lean outcomes as the oracle prints them |

### Why the core interpreter

The core was written for the C++ slice, and C's slice here is a subset of what it
models: `int` is
`IntKind.i32` with checked signed arithmetic (overflow, division by zero,
`INT_MIN / -1`, `INT_MIN % -1`, negation overflow and shifts by a count outside
0..31 are `ub`); `_Bool` is `bool`; a struct is a positional record copied by
value; a fixed array `T[n]` is a `seq` of exactly `n` elements with `ub` on an
index outside it, read and written in place through `Place`. What C means
differently, the frontend absorbs (no core change):

- comparisons, `!`, `&&`, `||` give `int` in C: the frontend keeps them as the
  core's `bool` and emits `conv .i32` wherever C uses one as an `int`; an `int`
  condition gets `toBool`; a store into `_Bool` gets `toBool` (clang's
  `IntegralToBoolean`), a `_Bool` in arithmetic `conv .i32` (`IntegralCast`);
- `<<` has C++20's meaning in the core; C17 makes a negative signed left
  operand or an unrepresentable signed result undefined: C's `<<` and `<<=`
  are the C library entry `c::shl` (`Lib/Std.lean`), not the core's `shl`;
- the integer types other than `int` are the core's other `IntKind`s
  (`signed char` `i8`, `short` `i16`, `long` and `long long` `i64`,
  `__int128` `i128`, the unsigned forms `u8`..`u128`); clang's AST makes every
  promotion and usual arithmetic conversion an explicit cast, which the
  frontend emits as `conv`;
- the end of a non-`void` function: the core's `fallOffEnd` is `ub` even when
  the value is unused; `-Werror=return-type` rejects every program where clang
  sees the end can be reached, so it is emitted only where it is unreachable;
- C's sequencing rules (below), not C++'s.

## Outcomes

One line per case (`tools/README.md`, "The outcome format"):

| Line | Oracle | Lean |
|---|---|---|
| `OK <value>` | exit 0 and the harness's one line | the call returned |
| `EXC abort` | death by SIGABRT, from `abort()` | `Abrupt.fault "abort"` (`c::abort`) |
| `EXC ub [O0=..\|O2=..\|san=EXC ub]` | a report of undefined behaviour (sanitized build); the note in brackets is every build's outcome | `Abrupt.ub` (`EXC ub`); the note is not compared |
| `MODES O0=..\|O2=..\|san=..` | the three builds disagree and the sanitized build reported no undefined behaviour | never: a divergence, surfaced |
| `TIMEOUT`, `CRASH <how>` | timeout; any other signal or exit | never (`FUEL` vs `TIMEOUT` is the only discard) |

Values: integers in decimal, `_Bool` as `True`/`False`, a struct as `(f1,f2)`, an
array as `[a,b]` (all `n` elements), `void` as `None`. Case arguments are JSON
read at the parameter types: an integer for an integer type (inside it), `true`/`false`
for `_Bool`, a list of the fields for a struct, a list of at most `n` elements for
an array (the rest zero, as in a C initializer).

### Deciding undefined behaviour

A sanitizer report is positive evidence of undefined behaviour; its absence
proves nothing. So: the sanitized build is `-O0` (at `-O1` a dead out-of-bounds
read is deleted before the sanitizer sees it, measured) with
`-fsanitize=undefined,address,array-bounds -fno-sanitize-recover=all` and
`-fstrict-flex-arrays=3` (without it a trailing member array is not
bounds-checked, measured); reports go to files under a directory the harness owns
(`ASAN_OPTIONS`/`UBSAN_OPTIONS` `log_path`), never read from the program's
stderr. Every kind of undefined behaviour the slice can reach is one the
sanitizers see: signed overflow, division, negation and shift UB (UBSan),
indexing (a declared array's index by the typed `array-bounds` check; an
index through a walked pointer by AddressSanitizer, which sees every access
outside a whole local object, the only objects such a pointer may point
into: "Pointer walks" below). The kinds they cannot see are rejected
by the frontend: reading an uninitialised object (a local has an initializer,
which may not mention the variable itself, or is a scalar assigned before
every read: "Uninitialised locals" below), unsequenced side
effects (side effects only at statement level), pointers, aliasing.

Positive sanitizer evidence decides. When the sanitized build reports undefined
behaviour the case is `EXC ub`, whatever O0 and O2 did: their outcomes are
undefined and do differ (`handwritten/ints.c` `quot [1,0]`: O0 SIGFPE, O2 an
arbitrary value; `shr [1,32]`: O0 `OK 1`, O2 arbitrary), so they are shown,
never compared. The oracle line carries them, `EXC ub [O0=CRASH SIGFPE|O2=OK
-1104813936|san=EXC ub]`; `hooks.split_outcome` makes the driver compare only
`EXC ub` against Lean and list the brackets in the `agree` row
(`oracle_notes`; a `diverge` row shows the whole line). When the sanitized build
reports nothing, any disagreement of the three builds is `MODES`, a divergence.
A sanitizer report that is not undefined behaviour is a harness error in either
case (below, "Stack").

## Limits

- **Integers**: `signed char`, `short`, `int`, `long`, `long long`,
  `__int128` and their unsigned forms, and plain `char`, signed by the pin
  (`-fsigned-char`: `i8` like `signed char`; character and string literals
  stay rejected, so plain `char` holds small integers:
  `handwritten/plain_char.c`), two's
  complement, LP64. Signed overflow, division by zero, `MIN / -1`, negation
  overflow and shifts by a count outside `0..N-1` are `ub` at every width, `<<`
  of a negative signed value or into or past the sign too (C17 6.5.7p4);
  unsigned arithmetic wraps. Conversion to a signed type that cannot hold the
  value wraps modulo 2^N, and `>>` of a negative value is arithmetic (both
  implementation-defined, fixed by the pin). Literals are checked on their raw
  token (decimal, octal, hex, `u`/`l`/`ll` suffixes); a literal whose type is
  not `int` implicitly converted to a signed type that cannot hold every value
  of its type is rejected (`return 0x80000000;`, `int m = -2147483648;`:
  write a cast or `INT_MIN`), except in a `static const` initializer, where
  a literal of an unsigned type is admitted and wraps as the pin does
  (`static const int32_t m = 0x80000000;` is INT32_MIN; one of a wider signed
  type, `2147483648`, stays rejected: clang warns the value changes;
  `handwritten/const_unsigned_literal.c`), and where the literal (under
  unary `-`/`+` and parentheses) is the whole initializer or assigned value
  of an object, `int32_t m = 0x80000000;`, `*q = 0x80000000;`, `p.s =
  0xFFFE;`, if its value fits in the target's width (so the conversion
  only reinterprets the bits; `int16_t s = 0x18000u;` and `int x =
  0x100000000u;` change the value, clang warns, rejected). An unsigned
  literal returned, passed as an argument or in arithmetic stays rejected
  (`handwritten/assigned_unsigned_literal.c`, `reject/assign_*literal*.c`,
  `return_unsigned_literal.c`, `arg_unsigned_literal.c`). Case arguments outside the parameter's type are
  malformed cases (an `error`), never outcomes; the harness prints 128-bit
  values with its own decimal printer.
- **typedef** at file scope, naming an integer type, `_Bool` or a struct,
  also an anonymous struct defined in it (`typedef struct { ... } T;`, C17
  6.7.8p3: the struct is identified by `T`; clang spells it `struct T`, so a
  struct tag `T` beside it is rejected; a function with such a parameter or
  result is tested through callers: the oracle harness names case types
  `struct T`; `handwritten/typedef_anon_struct.c`, `reject/typedef_anon_struct_*.c`);
  from the headers only the exact-width `<stdint.h>` types, `intptr_t`,
  `uintptr_t`, `intmax_t`, `uintmax_t`, `<stddef.h>`'s `size_t` and
  `ptrdiff_t` (all `long` or `unsigned long` on the pinned target, checked
  against the headers; no pointer conversion is in the slice) and the
  compiler's `__int128_t`/`__uint128_t` (`handwritten/std_integer_typedefs.c`;
  `ssize_t` is POSIX: a program declares its own); the minimum-width
  `int_leastN_t`/`uint_leastN_t` and fastest `int_fastN_t`/`uint_fastN_t`
  (N = 8, 16, 32, 64; implementation-defined, C17 7.20.1.2-3: on the pinned
  glibc least-N is the exact-width type, fast-8 is `signed char`/`unsigned
  char`, fast-16/32/64 `long`/`unsigned long`, each checked against the
  headers, and the headers' `__`-aliases they are declared through, which
  clang may print as a common type, admitted as theirs;
  `handwritten/stdint_least_fast.c`).
- **enum** at file scope (named, anonymous, in a typedef): the constants are
  `int` constants; the enum type is its compatible integer type, on the pinned
  clang `unsigned int` if no constant is negative, else `int`
  (implementation-defined, C17 6.7.2.2p4; `handwritten/enums.c`).
- **`static const` objects** (lookup tables), at file scope and in blocks:
  integer, `_Bool`, struct or array types, with constant initializers folded
  by the frontend as the pinned clang does; an initializer that would be
  undefined at run time is rejected. A block-scope one has static storage
  duration (initialized once, before the program starts) and is a value of
  the translation like a file-scope one, found by its declaration, so
  shadowing and equal names in different functions are exact
  (`handwritten/static_const_locals.c`). Such an object may be a
  multidimensional array `T[a][b]...` (an array of arrays, the core's
  nested `seq`), read by `t[i][j]`; each index is bounded by its own
  dimension (`t[0][3]` of an `int[2][3]` is `ub` though the element it would
  denote lies inside the object, as the sanitized build reports:
  `handwritten/multidim_tables.c`); a row is never used as a value (no
  decay to a pointer, but for a pointer into a table: "Pointer walks"). `const` locals are ordinary locals
  (clang rejects every write), and so are `const T x` parameters passed by
  value: `T x`, the argument converted to the unqualified `T` (C17
  6.5.2.2p7); `volatile` stays rejected (`handwritten/const_value_params.c`,
  `reject/const_value_param_*.c`, `volatile_value_param.c`).
- **Arrays**: constant length 1..4096 (`MAX_ARRAY_LEN`), and no object over
  64 KiB (`MAX_TYPE_BYTES`). The core's `seq` is a list, so indexing costs the
  index; 4096 keeps a sweep of the largest array well inside the fuel and time.
  Boundary evidence: `handwritten/aggregates.c` (`int a[4096]`, index 4095 and
  4096), `reject/array_too_long.c` (4097), `reject/struct_too_big.c`. A case
  argument may fill such an object: `handwritten/bounds_args.c` passes fully
  populated 64 KiB arguments (1024 structs of 16 ints, returned whole; four
  4096-int arrays; one 4096-int array). The case `#eval`s run with Lean's
  `maxRecDepth` raised (`hooks.lean_prepare`); at the default, a full argument
  of 512 structs failed elaboration (DIVERGENCES.md 6).
- **Stack**: no recursion (a cycle in the call graph is rejected). Call chains
  are at most 64 deep (`MAX_CALL_DEPTH`) and the frame weights of a chain sum to
  at most 2 MiB (`STACK_BUDGET`), against the oracle's 8 MiB stack
  (`RLIMIT_STACK`, `oracle.toml stack_bytes`). A frame's weight over-estimates
  its size in every build: 4x the bytes of its parameters, locals, result and
  call temporaries, plus 64 a slot and 512 (measured: a function with a 16 KiB
  array and a 16 KiB struct parameter has a 32.8 KiB frame at -O0 (`sub
  $0x8020`); the sanitized build moves locals to ASan's fake stack and uses
  less). The harness adds one frame: each case is its own `noinline` function
  (`hooks.py` `lhl_case<i>`) holding that case's arguments and result, and its
  copies of them for the call, at most 2x the bytes of the parameters and
  result plus the printer's few slots, less than half the called function's
  weight; `main` holds no aggregate. So a case's stack is at most 1.5x
  `STACK_BUDGET` (3 MiB) plus libc's, whatever the number of cases, and the
  oracle never overflows its stack on an accepted program; Lean never reports a
  value the oracle could not. A sanitizer report that is not
  undefined behaviour (ASan stack-overflow, SEGV, out of memory) is a harness
  error, never `EXC ub`. Boundary evidence:
  `handwritten/bounds_depth.c` (64) and `reject/deep_chain.c` (65);
  `handwritten/bounds_stack.c` (31 functions with 16 KiB arrays, weight
  2 055 328) and `reject/stack_weight.c` (32); `handwritten/harness_cases.c`
  (210 cases of a function of seven 64 KiB structs, the most parameters the
  weight admits; measured -O0 and san: `lhl_case0` frame 0xe0020, `seven`
  0x70900, together 1.35 MiB).
- **Types**: nested at most 64 deep (`MAX_TYPE_DEPTH`; `int`/`_Bool` 1, an
  array or struct one more than its element or deepest field) and at most 200
  structs (`MAX_STRUCTS`). The case runner converts arguments with fuel
  `C.typeFuel` = 100 (`Semantics/Run.lean`), which `features_test.py` checks is
  at least the depth bound, so an accepted case never gets stuck there. The
  bound is far below where the pinned clang fails: a struct/array chain
  initialised with `{0}` compiles at depth 602 and crashes clang's initializer
  checker at 902 (measured, 8 MiB compiler stack; alternating struct and array
  levels crash it from 300-400). Boundary evidence: `handwritten/bounds_types.c` (64) and
  `reject/type_depth.c` (65); `handwritten/bounds_structs.c` (200) and
  `reject/too_many_structs.c` (201).
- **Fuel**: `hooks.FUEL` = 1 000 000 bounds the evaluation's nesting depth, and
  each iteration of a running loop nests one level, so one loop runs at most
  about that many iterations (measured: 100 000 iterations in 7.7 s, 2 000 000 in
  128 s; `spin(300000)` agrees). Lean `FUEL` against an oracle `TIMEOUT` is the
  only discarded mismatch; `FUEL` against a value is a divergence. So **long
  loops are a known, loud gap**: an empty
  `for (int i = 0; i < n; i++) {}` agrees at `n = 900 000` and diverges (`OK 7`
  against `FUEL`) at `n = 999 990` (and at `n = 2 000 000`).
  The gate reports it, never drops it; conformance cases stay below it; a proof
  chooses its own fuel. A loop C may
  assume terminates (C17 6.8.5p6) and that does not, could be deleted at -O2:
  that shows as `MODES` (a divergence), never as a silent agreement.
- **Size**: at most 200 functions, 200 structs, 256 locals a function, AST depth 200, lists of
  4000, 100 000 nodes, 200 000 bytes of source.
- **Evaluation order** (C17 6.5p2-3, 6.5.2.2p10, 6.5.16p3, 6.7.9p23): the only
  side effects inside expressions are calls and compound assignments (`=`,
  `++`, `--` are statements, but for an assignment in a condition, below),
  and a call can only end abruptly (abort,
  undefined behaviour) or return, so the order of unsequenced operands
  matters only for which abrupt end happens first. A compound assignment
  inside an expression (`a += (b >>= 2)`) runs before the rest of its
  statement, its value the stored one, like a call with out-parameters
  (below): only where it is not conditional and its object is named nowhere
  else in the statement, which makes the order unobservable (modifying an
  object and reading it unsequenced is undefined, C17 6.5p2; the pin's
  -Werror=unsequenced sees variables, not elements or fields;
  `handwritten/compound_subexpr.c`, `reject/compound_sub_*.c`). The frontend rejects a set of unsequenced operands (of a binary
  operator, a call's arguments, an initializer list, an array and its index, an
  assigned element's index and the value) when one contains a call and another
  contains a call or an operation that may be undefined (`+ - * / % << >>`,
  negation other than of a constant whose negation fits its type, so
  `-1 - f(x)` is admitted: `handwritten/negated_constant_beside_call.c`,
  `reject/neg_*.c`; an index other than a constant inside the length). `&&`, `||`, `?:`
  and statements sequence their operands: the core evaluates them in C's order.
- **register**: `register` (C17 6.7.1p6) on a block-scope object or a
  parameter of an integer type or `_Bool` is a hint and is ignored; its
  only other meaning, that the address may not be taken, clang enforces
  (`&x` does not compile). On a pointer parameter it is admitted too: the
  pointer keeps its mode (in-, out- or walked parameter) and `&p` does
  not compile (`handwritten/register_pointer_params.c`). On an
  array, a struct, a union or a pointer local it is rejected (a
  `register` array's value is undefined when used, 6.3.2.1p3, and clang
  compiles that silently), as is `auto`
  (`handwritten/register_storage.c`, `reject/register_*.c`,
  `auto_local.c`).
- **Assignment in a condition**: `x = e` inside the controlling
  expression of an `if`, `switch`, `while` or `for` (`if ((x = f(y)) !=
  0)`, `while ((c = next()) > 0)`), `x` an integer or `_Bool` object (a
  variable, field or element), not in a `?:` branch or a comma operand
  (a `&&`/`||` right operand: below), runs before the rest of the
  expression into a
  fresh temporary, the expression's value the stored one (C17 6.5.16p3), as
  a compound assignment inside an expression does: its object may be named
  nowhere else in the expression but in `e` (modifying and reading it
  unsequenced is undefined, 6.5p2), and it counts as a call for the
  unsequenced check. A loop's assignment runs before every test (`loop
  true { x = e; if (!c) break; body } step`), so a loop condition may not
  also hold a call with out-parameters or a compound assignment. The
  definite assignment analysis counts it as assigning `x`. Elsewhere (a
  `do` condition, a `return`, an initializer) it stays rejected
  (`handwritten/assign_in_condition.c`, `reject/cond_assign_*.c`).
  In an operand of `&&` or `||` of such an expression (`if ((r = a - b)
  == 0 && (r = c - d) == 0 && ...)`), C17 6.5.13p4/6.5.14p4 sequence the
  left operand before the right and evaluate the right only if needed: if
  the right operand holds an assignment, the operator becomes statements,
  `decl t A; if (t) { B's assignments; t = B }` (`||`: `if (!t)`), its
  value `t`. Only assignments may be hoisted into a right operand (a call
  with out-parameters, a compound assignment, a walked pointer's step and
  an overflow builtin stay rejected there); each assigned object may be
  named in the other operand (sequenced) but nowhere in its own operand
  but its assignment, nor elsewhere in the expression; the definite
  assignment analysis counts the right operand's assignments as not
  definite after the operator (`handwritten/assign_in_logical.c`,
  `reject/cond_assign_and_*.c`, `cond_assign_or_*.c`).
- **Chained assignment**: `a = b = e;` as a statement (also `a = b = c = e;`)
  is `b = e;` then `a` gets `b`'s value after the store (C17 6.5.16p3: an
  assignment expression's value is its left operand's after the
  assignment), converted to `a`'s type by clang's casts around the inner
  assignment; nothing runs between the store and the read back. Only for
  places without an index, a bit-field, a union member or `volatile`, and
  only when the two places are distinct objects (different variables,
  different fields): `x = x = e` updates `x` twice, unsequenced (6.5.16p3,
  6.5p2; clang's -Werror=unsequenced rejects it for a variable, the frontend
  for a field). The definite assignment analysis counts the inner
  assignment first (`handwritten/chained_assign.c`, `reject/chained_assign_*.c`).
- **Comma**: `a, b` evaluates `a`, discards it, then `b` (C17 6.5.17), as a
  statement, in `for` headers and inside expressions, where its value is
  `b`'s; an undefined left operand is still `ub` (`handwritten/comma.c`).
- **Casts to void**: `(void)e;` as a statement evaluates `e` and discards
  its value (C17 6.3.2.2; `(void)0` of an empty assertion macro, `(void)x`,
  `(void)f(x)`): a discarded operation that is undefined is still `ub`
  (`handwritten/void_casts.c`); inside an expression it is rejected.
- **Names**: ASCII identifiers; `main` and `lhl_*` are the harness's; as
  C17 7.1.3 reserves: no `__x` or `_X` in any scope, no other leading
  underscore at file scope (block-scope variables, parameters and fields
  may be `_x`, `_0`, `_`: `handwritten/underscore_names.c`; the headers'
  only macros spelled so, glibc's function-like `_tolower`/`_toupper` in
  `<ctype.h>`, are outside the harness's headers and the pinned `-std=c17`
  mode); a program that is part of a C implementation (README, "Reserved
  names of an implementation") may declare its own; at file scope none the standard headers declare (read from
  the pinned compiler's headers by program) or C17 7.31 reserves; no field named
  like a macro of the standard headers other than `<tgmath.h>`'s (a field may
  be named like a library function, `exp`, `log`, `abs`: struct and union
  members have their own name space, C17 6.2.3, and only `<tgmath.h>`, which
  nothing includes, makes some of them macros; block-scope names may be
  library names too; `handwritten/field_library_names.c`, `reject/libc_*.c`). Macros: only object-like `#define`s of non-reserved
  names; the harness `#undef`s exactly the macros the frontend found (its own
  list, `c2lhl.py --sigs`) before its own `#include`s. A comment on a
  directive's line, a line splice and any control character but tab and
  newline are rejected, so the frontend's directives are clang's (`reject/`
  `directive_comment.c`, `directive_comment_before.c`,
  `directive_trailing_comment.c`, `directive_splice.c`, `carriage_return.c`,
  `form_feed.c`, `macro_harness_name.c`, `macro_harness_call.c`).

## switch

`switch` (C17 6.8.4.2) is lowered without a core change: the controlling
value goes into a fresh local, the entry index (the item of the first equal
case constant, converted to the promoted controlling type; else `default:`;
else past the end) into another, and a loop that runs once executes each
top-level item of the body from the entry on, so fallthrough is the order of
the items and `break` is the core's `brk`. A `continue` in the body belongs to
the enclosing loop: a flag set before breaking out continues it after the
switch. Labels must be directly on the body's top-level statements (no jump
into a nested block); a declaration there before a label is rejected (jumped
over, indeterminate), as is a switch on an enum that covers every constant
without `default` in a non-void function (clang's `-Wreturn-type` treats it as
exhaustive, so a fall off the end would not be a compile error). Evidence:
`handwritten/switch.c` (78 cases), `reject/switch_*.c`.

## goto

`goto L;` and labels (C17 6.8.6.1) are lowered without a core change. A
label must be directly in a block's statement list (a chain of labels on
one statement too) and every goto to it inside that block: a jump forward
or backward within the block, or out of nested blocks, loops and switches
to it. A block holding targeted labels is split at them into segments; a
fresh local holds the entry segment, and a loop that runs once executes
each segment from the entry on, as `switch` does. A goto sets the function's
pending-jump local to the label's code and leaves by `brk`; every loop,
switch and such block it crosses checks the local after it and leaves too,
until the label's block, which makes the label's segment the entry and
runs again. A `break` or `continue` inside a block holding labels, for an
enclosing loop or switch, travels the same way (a pending break or
continue). Rejected: a jump into a block (a label in a block that does not
enclose the goto, on an `if`/loop body or a `case` statement), a label in a
switch body's statement list, a forward jump past a declaration (into its
scope with its initializer skipped: indeterminate; C17 forbids it only for
variably modified types), computed goto (a GNU extension, does not compile
under `-pedantic-errors`). A backward jump re-runs a declaration. The
definite assignment analysis (`check_assigned`, "Uninitialised locals")
follows goto paths: a label's state is the meet of the state falling into
it and every goto's, computed to a fixpoint (backward gotos make cycles).
Evidence: `handwritten/goto.c` (58 cases: backward loops, out of two nested
loops, out of a switch in a loop, from an inner loop's body to a label of
the outer one's, label chains, a normalisation routine's shared exit,
`break`/`continue` beside a backward goto, a re-run declaration, a do-while
left by a goto, ub and abort after a jump, nested label blocks),
`reject/goto_*.c`.

## Unions

A union (C17 6.7.2.1) at file scope, named or anonymous in a typedef, or
anonymous at block scope with its variables (`union { ... } u, v;` in a
function: the same checks, a fresh internal key; a named union or any
struct defined in a block rejected; `handwritten/union_block_anon.c`,
`reject/union_block_*.c`), with
members of integer types, constant-length arrays of them, and structs of
integer fields (named, or an anonymous struct type of a named member:
`union { uint64_t all; struct { uint32_t low, high; } s; }`), at the
target's layout, padding between and after the fields allowed. A union
value is its object representation, a `seq` of bytes (`opt u8`, `none` for a
byte never written; Lib/Std.lean "Unions"): an access `u.m`, `u.a[i]` or
`u.s.f` is the C library entry `c::uget` / `c::uset` on `k.width / 8` bytes
at the object's offset, little endian, so a read of another member than the
one last written reinterprets the bytes exactly as clang on x86-64 does
(6.5.2.3p3 and note 97; integer types have no padding bits there, so every
pattern is a value). A byte never written is unspecified in C; the model
makes its read `ub` (stricter; DIVERGENCES.md 10), and a store to a member
makes the bytes outside that member never written (6.2.6.1p7). An index of an
array member outside it is `ub` (`c::uidx`). A struct member of a named
type is also used as a whole: `u.s` as a value is the record of its
fields, each read with `c::uget` (its padding is never read: a struct's
value does not depend on it, 6.2.6.1p6); `u.s = v;` stores each field and
makes the struct's padding never written (`c::uclear`, 6.2.6.1p6), as does
a store into one of its fields (so reading those bytes through another
member is `ub`, stricter than C: DIVERGENCES.md 10). The software
floating-point shape `union { uint32_t ui; float32_t f; } u; u.ui = x;
return u.f;` is this (`handwritten/union_struct_whole.c`, 20 cases;
`Tests/Unions.lean`). An initializer sets its named (or first) member, an
array member's missing elements zero, a struct member from an initializer
list or a struct value (without calls: it is read once per field). Unions are
locals, parameters and results of internal functions (copied by value), never
case-function parameters or results, struct fields, globals, array elements
or pointees; an array member or an anonymous struct member used as a
whole, a `_Bool`, union or bit-field member, a struct member with a field
that is not an integer, and an unnamed (C11 anonymous) member are rejected. Evidence:
`handwritten/unions.c` (43 cases: double-word joins and splits, a 32x32
multiply through halves, signed reinterpretation, byte and half views,
`__int128` halves, compound assignment and `++` on members, copies,
`sizeof`, an index outside an array member), `handwritten/union_decl.c`,
`Tests/Unions.lean`, `reject/union_*.c`.

## Byte order

`c2lhl.py --byte-order big` translates for a big-endian target (`BIG_TARGET`,
`armebv7m-none-eabi`: Arm big-endian, ILP32): the program is the pinned target's
translation with each integer object in a union stored most significant byte
first (`c::ugetBE`, `c::usetBE` in `Lib/Std.lean`; offsets, sizes and the
never-written rules as in "Unions"). It is admitted only when nothing else differs
between the two targets (`target_independence`): clang's AST of the program for
`BIG_TARGET` (its defaults: 32-bit `long`, unsigned plain `char`) must have the same
shape, casts, operators, literals and, at every node, the same integer kind as for
the pinned target; bit-fields and pointer fields are rejected. So `long`, plain
`char`, `L` literals and `sizeof` (a `size_t`) are rejected; the fixed-width types
(`int64_t` is `long` on one target and `long long` on the other: both 64 bits) are
admitted. Evidence (`Conformance/byteorder/driver.py`, run by the C gate): the
handwritten union programs agree, case by case, with the pinned clang's own
evaluation for `BIG_TARGET` (each call constant-folded at -O2; no big-endian machine
runs here) and, translated without the flag, with the same fold for the
little-endian twin `armv7m-none-eabi`; the rejection programs are rejected for their
reasons. Mutants killed (by hand, recorded in the commit): `bytesBE` not reversed
(20 cases diverge), `readBE` not reversed (16), the flag ignored by the frontend (22
cases diverge, 5 rejection programs accepted).

## Pure calls

C leaves the order of operands unspecified (C17 6.5p3); two calls among them are
indeterminately sequenced (6.5.2.2p10). The frontend rejects two calls side by
side (`unsequenced`) unless both are calls of `ub_only` functions: no loop,
`switch`, `goto`, `abort`, recursion, mutable global, pointer parameter or
out-record in it or anything it calls, every call in it of such a function or of
`__builtin_clz`/`__builtin_ctz`. Such a call is pure and ends only by returning a
value or by undefined behaviour; so the run is undefined if either call is, in any
order, and otherwise both orders give the same values. The interpreter evaluates
left to right. Evidence: HW `pure_calls.c` (nested calls, UB in one operand), R
`pure_calls_*.c` (a loop, `abort`, a global, an out-parameter, a looping callee
two levels down); mutant "every function ub_only" accepts 3 rejection programs.

## Mutable globals

A file-scope object `T g = init;` or `T g;` (`static` or not; `T` an integer
type, `_Bool`, a struct or an array of these, multidimensional arrays included:
`handwritten/global_matrix.c`) is state threaded through the
translation, no core change: every function that names `g`, or calls one that
does (to a fixed point), takes it as an extra trailing parameter (the Lean
function `f$g`); a function that writes it (an assignment, compound
assignment or `++`/`--` whose place is rooted at `g`), or calls one that
does, returns it in its `$out` record after the out-parameters (copy-out),
and the caller assigns it back after the call, as for an out-parameter. A
case function keeps its C name: an entry `f` calls `f$g` with the globals'
initial values (the static initializer folded like a `static const` one, zero
without one, C17 6.7.9p10), since each case runs in a fresh process. Why this
is C's meaning: concurrency is out of scope, no pointer to a global exists
(`&g` is rejected), and a call writing `g` is hoisted before the rest of its
statement only when `g` is named nowhere else in the statement (C17 6.5p2
leaves the order of that access and the call's indeterminate) and the call is
not conditional (a loop condition, `&&`/`||`, `?:`). Rejected: `extern` (a
definition elsewhere), `_Thread_local`, a second declaration (tentative
definitions), qualifiers other than `static const`, `&g`. Evidence:
`handwritten/globals.c` (31 cases: a rounding mode and sticky exception
flags set and read across three call levels, a struct counter, a histogram
array without an initializer, a `_Bool` mode toggled, abort and ub after a
write, a global in a loop condition), `global_var.c`, `static_global.c`;
`reject/global_*.c`.
## ctype

`<ctype.h>` may be included; `isdigit(c)` and `isspace(c)` are admitted.
glibc defines each as a macro reading its classification table,
`((*__ctype_b_loc ())[(int) ((c))] & (unsigned short int) _ISdigit)`; the
frontend recognises each expansion at the macro's token (`ctype_refs`, the
pattern exactly) and calls the library entry `c::isdigit` / `c::isspace`
(`Lib/Std.lean`), glibc's value in the C locale: the class bit of the table
(`_ISdigit` = 2048, `_ISspace` = 8192) or 0. The program runs in the C locale:
it is the locale at startup (C17 7.11.1.1p4) and the slice admits no
`setlocale`. An argument that is neither EOF nor representable as `unsigned
char` is undefined (C17 7.4p1): the model says `ub`, where glibc returns a
table entry (for -128..-2) or reads out of bounds, and no sanitizer reports
it; the model is stricter than the oracle there, which only strengthens a
proof of no `ub`, and the conformance programs have no such case. Every
other `<ctype.h>` function, and any other use of `__ctype_b_loc`, is
rejected. Evidence: `handwritten/ctype_c_locale.c` (34 cases: EOF and every
class boundary, a counted range of 257 values, a small parser),
`reject/ctype_*.c`. Character constants (one plain character or a simple
escape) are `int` literals (C17 6.4.4.4p10): `handwritten/grown_char_*.c`,
`reject/char_*.c`.

## errno

A program may include `<errno.h>` and read and set `errno` (C17 7.5):
`int e = errno;`, `if (errno == EOVERFLOW)`, `errno = ERANGE;`, `errno +=
k;`. glibc defines it as `(*__errno_location ())`; each expansion of the
macro in the program is a reference to a mutable global `errno` of type
`int` (`errno_refs`), threaded as any mutable global ("Mutable globals"):
every function reading it takes its value as a parameter (an environment
read: unknown to the function, an `int`), and one writing it, or calling
a function that does, copies it out to its caller (a state change the
caller observes). A case starts with 0: errno is zero at program startup
(7.5p3), and the harness calls only `atoi` on a decimal numeral before
the case function, which does not set it (measured in every build). No
library function in the slice changes errno (`abort` never returns;
every other library call is rejected), and no pointer to it exists
(`&errno` is rejected as the address of a global), so the program's own
writes are its only changes. As for any global, errno named beside a call
that writes it, two calls writing it in one expression, or a direct use
of `__errno_location` are rejected. Evidence: `handwritten/errno_state.c`
(17 cases: errno cleared, set to EOVERFLOW by a callee on overflow and
read back; read at entry; saved and restored around failing calls; set
two calls down, compound assignment and `++`, abort after setting it;
overflow of errno itself is `ub`), `reject/errno_*.c`.

## Reserved names of an implementation

C17 7.1.3 reserves `__x`, `_X` (and `_x` at file scope) for the
implementation. A program under verification may be part of one (a C
library, or a library written like one: `struct _Span`, a `__to_secs`
helper, a `__gmtoff` field); it says so with a line `// lhl-implementation`.
Then the functions, struct and enum tags, typedefs and fields it declares
may have reserved names, each listed in a comment of the translation
(`-- reserved identifier (C17 7.1.3), declared by the program: ...`).
Objects, parameters, locals, enumeration constants and macros keep the
rule. A reserved name is still rejected where it clashes with the pinned
toolchain: a keyword or builtin of the compiler (asked of its preprocessor,
`__is_identifier`, `__has_builtin`), a macro of the standard headers or the
compiler, a name the headers declare at file scope, and, but for a field,
any identifier token of the preprocessed headers (a typedef named like a
prototype's parameter would change how the harness's `#include`s parse).
A function is also rejected if its name is a symbol of the pinned link in any
oracle build: defined or referenced by the startup objects (`Scrt1.o`,
`crti.o`, `crtbeginS.o`, `crtendS.o`, `crtn.o`), libc, `libc_nonshared.a`,
the dynamic linker, libgcc or the sanitizer runtimes (the inputs `ld -t`
lists for a program that is only `main`, read with the pinned `llvm-nm`),
or defined by the linker (`_end`, `__bss_start`). Such a function would take
the place of the toolchain's (`__gmon_start__` is called by the startup code
when defined, `__cxa_atexit` by the sanitizer runtime) or not link (`_init`).
compiler-rt's builtins (`__mulosi4`) are not linked in any oracle build (the
pinned link uses libgcc), so a program may define functions with their names.
Evidence: `handwritten/reserved_own_names.c`,
`handwritten/reserved_own_runtime_names.c`, `reject/reserved_own_*.c`.

Such a program may also define a struct or enum tag that a standard header
declares without a leading underscore (`struct tm` of `<time.h>`), since a C
library defines its own. That header is outside the oracle's translation
unit: a program may include only `<stdbool.h>`, `<stdlib.h>`, `<limits.h>`,
`<stdint.h>`, `<stddef.h>` and `<errno.h>`, and the harness adds only `<stdio.h>`,
`<stdlib.h>` and `<string.h>`. So the definition is admitted unless an
identifier token of those headers is the same name (`struct div`:
`div_t`'s `div` is one; "a tag named by a header the oracle's translation
unit includes"), or a macro. It is listed with
the reserved names of the translation. Functions, objects and typedefs named
like a library declaration stay rejected, and so does any program without
the marker. Evidence: `handwritten/implementation_library_tag.c`,
`reject/impl_tag_*.c`.

## Uninitialised locals

A scalar local may be declared without an initializer (`int x;`, through
typedef names too); the core's `declUninit` gives it no value, and a read
before an assignment is `ub`. No build of the oracle reports such a read
(MemorySanitizer is not part of the pin, and `-Werror=uninitialized` only
sees some paths), so the frontend rejects every program in which a read is
not preceded by an assignment `x = e;` on every path (`check_assigned`: a
forward definite-assignment analysis over the structured body; `return`,
`break`, `continue`, `goto` and `abort();` end a path (a goto's state flows to its label: "goto"); a loop body may run zero
times, `while (1)` and `for (;;)` are left only by `break`; a `continue`
reaches the step or the `do` condition; `&x` for an out-parameter reads `x`,
its copy-in, unless the callee writes `*p` before any read on every path to
a return, `pointee_written` (README, "Out-parameters"): then the call
assigns `x`, the indeterminate value copied in is never observed, and the
translation copies in a zero; otherwise the rejection names the call and
the parameter; `handwritten/uninit_out_args.c`, `reject/uninit_out_*.c`).
A struct local without an initializer is tracked per scalar
member (nested structs too): `v = e;` assigns every member, `v.f = e;` (and
`v.f.g = e;`) those under the path, and a read of `v` or `v.f` needs every
member under it assigned on every path (a compound assignment and `&v` for an
out-parameter read); since no member is read before it is written, the model
starts it at the zero value. An array, and a struct with an array member,
without an initializer is rejected (no per-element tracking). Struct
evidence: `handwritten/uninit_structs.c` (15 cases), `reject/uninit_struct_*.c`. Evidence: `handwritten/uninit_locals.c` (24 cases),
`Tests/Uninit.lean` (a missed read is `ub`, never a value), `reject/uninit_*.c`.

## Bit-fields

A `signed int` or `unsigned int` bit-field of width `w` holds its value at
`i32` or `u32` in the record; the frontend wraps every store to `w` bits
(unsigned modulo 2^w; signed in two's complement, the pinned clang's
implementation-defined choice), so the core is unchanged and a read is the
field itself. Promotions are clang's (an unsigned field narrower than 32 bits
reads as `int`). Case arguments never hold one (the harness's initializer
would wrap; `case_funcs`). Evidence: `handwritten/bitfields.c` (27 cases).

## double

`double` is IEEE binary64 (C17 annex F on the pinned x86-64 target), as `Val.f64` bits;
`Lib/F64.lean` implements `c::f64::…` over FloatLib's certified binary64 in
round-to-nearest-even: `+ - * /` (never undefined), the quiet comparisons, `of_int`
(nearest even), `to_int` (truncation; out of the target kind's range, an infinity or a NaN
is undefined behaviour, as UBSan's float-cast-overflow reports), `fabs`, `floor`. The
frontend admits `double` scalars (locals, parameters, out-parameters), literals of type
`double`, the two integer conversions, arithmetic and comparisons at `double`, `?:` and
`fabs`/`floor`; the oracle links `-lm`. Evidence: `handwritten/doubles.c` (27 cases agreeing
with clang 21.1.0 at O0, O2 and sanitized, among them out-of-range conversions and the
integer overflow before a conversion, both `ub`); rejection near misses `reject/double_*.c`
(float, long double, compound assignment, negation, a double condition, arrays, struct
fields, case signatures, other math functions, float literals).

The `c::f64::…` entries are in their own table, `CLib.libF64` (`Lib/F64.lean`), which
handles them and passes every other key to `CLib.lib` (`Lib/Std.lean`); `CLib.lib` does
not import FloatLib and reaching a `c::f64::` key there is `stuck`. A translation defines
`lib`, the table it runs with: `CLib.libF64` (and imports `C.Lib.F64`) if it calls a
`c::f64::` entry, else `CLib.lib`; the conformance harness runs `C.runCase` with it. A
statement about a program without `double` therefore names no FloatLib or Mathlib
constant, so a checker that re-checks everything a statement reaches (a pinned theorem's
export and kernel replay) does not re-check FloatLib's binary64 model and Mathlib's reals.
Evidence: `Tests/LibClosure.lean` (`CLib.lib` and `C.runCase` reach no FloatLib or Mathlib
constant, `CLib.libF64` does; a `c::f64::` key is `stuck` in `CLib.lib` and computed in
`CLib.libF64`, which passes the other keys to `CLib.lib`), and `handwritten/doubles.c`, which
the harness runs on `CLib.libF64`.

## Out-parameters

A struct may hold a field of an object pointer type that nothing uses (a
broken-down time's zone name, a list link): the field is a placeholder in
the record (8 bytes in the layout, so `sizeof` agrees), every use of it (a
read, a write, `&`, `sizeof`, an initializer other than an omitted one) is a
rejection, and a struct holding one is not a case type (it is tested through
a caller). Evidence: `handwritten/unused_pointer_field.c`,
`reject/ptr_field_*.c`. Otherwise pointers exist only as walked
parameters (below, "Pointer walks") and as parameters used as
out-parameters: no pointer
value is ever made.

- `T *p` (`T` an integer type, `_Bool` or a struct, through typedef names
  too) is an out-parameter: its slot holds the pointee's value, copied in at
  the call; `*p` and `p->m` read and write the slot; the function returns
  the record `$out` of its result (`unit` for `void`) and the final values
  of its out-parameters (copy-out). `const T *p` is an in-parameter, passed
  by value (clang rejects every write through it). `T *const p` and
  `const T *const p` are the same: the parameter object itself is const
  (clang rejects assigning it; C17 6.7.3), which changes nothing for the
  pointee (`handwritten/const_pointer_params.c`); `restrict` and `volatile` pointers stay rejected.
- A call `f(..., &D, ...)` with `D` a local or parameter, `.` fields of one,
  or `*q`/`q->m` of the caller's own pointer parameter (or `q` itself,
  passed on) runs, into a fresh temporary, before the rest of its statement;
  each out-argument's place is then assigned its value, and the call's value
  is the temporary's field 0.
- Why this is C's meaning: within a call, the callee's writes through `p`
  are the only accesses to `D` (no other pointer exists, no global is
  writable, `D` is named nowhere else in the statement, so no other argument,
  no in-parameter and no operand beside the call aliases it), so writing
  `D` at the return instead of at each store is not observable; an abrupt
  end (`abort`, undefined behaviour) ends the program either way. Hoisting
  the call before the other operands of its statement is sound because they
  contain no call and no operation that may be undefined (`unsequenced`),
  and the call is never conditional (a loop condition, `&&`/`||` right
  operands and `?:` branches are rejected).
- Disjoint fields: two out-arguments of one call may designate fields of
  one object whose field paths are not prefixes of each other (`f(&v.x,
  &v.y)`, `carry(60, &p->in.lo, &p->in.hi)`; `field_path`). In C the two
  pointers designate non-overlapping objects, so the callee's stores through
  one never reach the other; the model's two copies are separate objects
  and the copy-out assigns two different places, in an unobservable order.
  A field with its enclosing struct, the same field twice, array elements
  and any other mention of the object in the statement stay rejected.
  Evidence: `handwritten/out_disjoint_fields.c`, `reject/out_fields_*.c`.
- One exception to "named nowhere else": the call's own by-value
  arguments without calls may name `D` (`add(v, &v, w)`, `set_k(v,
  &v.k)`). C evaluates every argument before the call (C17 6.5.2.2p10)
  and a by-value parameter is a fresh object, so the callee sees `D`'s
  value from before the call while it writes `D` through `p`: exactly the
  model's copy-in. A `const T *` in-argument naming `D` stays rejected (in
  C it aliases the object written; but see the next item), as does a mention anywhere else in the
  statement or in a nested call's arguments. Evidence:
  `handwritten/out_arg_by_value.c` (14 cases), `reject/out_byval_*.c`.
- A second exception: the same object (the same designator `&D`) as a
  `const T *in` in-argument and a `T *out` out-argument of one call,
  `abs_one(&x, &x)`, when the callee reads each part of `*in` before it
  writes that part through `out` (`reads_before_write`). Then every read of
  `*in` sees the value from before the call, as the model's by-value copy
  does, the callee's reads of `*out` see its own writes, and the copy-out
  is the final value: copy-in/copy-out is C's meaning. Parts are field
  paths (an index any element, `*p` the whole object). The analysis takes
  the body's statement-level expressions in textual order (conditions and
  `for` parts their own units): a read conflicts with an overlapping write
  of an earlier unit, with one inside an expression of its own unit
  (`(*out += 1) + *in`; the unit's own top-level store, `*out = *in + 1`,
  follows its operands' reads, C17 6.5.16p3), and with any overlapping
  write in a loop enclosing both, unless both index the same array by the
  loop's counter (a `for` stepped by `k++`/`k--` on a signed `int`/`long`
  automatic local of the function (not a global, which a callee could
  reset: `reject/inout_global_counter.c`) only read in the condition and body: each iteration a different
  element, so `for (k...) out->a[k] = f(in->a[k]);` is elementwise in
  place). Passing `out` on to an out-parameter writes the whole object,
  passing `in` on reads it; a body with `goto` or a local alias of either
  is rejected, as is a cast-away `in`. Evidence:
  `handwritten/in_out_same_object.c` (26 cases: saturating absolute value,
  elementwise and prefix-sum loops, disjoint fields, a whole-struct
  rotation read back through `out`, a write through a nested call after
  every read, abort and ub after a write), `reject/inout_*.c` (a field
  swap, a shifted index, nested loops, a changed counter, a file-scope
  counter reset by a callee, a `while` loop, a
  read after a nested call's write, `in` and `out` passed on together, a
  read in the loop condition, a write inside an expression, a cast-away
  `in`, a field beside its struct), and still `reject/out_in_and_out.c`,
  `out_byval_in_pointer.c`.
- `const T *p` cast to `T *` and written through (`T *d = (T *)p;
  d->m = ...;`, `((T *)p)->m = ...`, `*(T *)p = ...`): C17 6.7.3p6 makes
  the write undefined only when the object itself is const, so such a `p` is
  an out-parameter (copy-in/copy-out, the same aliasing rules), and so is a
  caller's own `const T *q` passed on to it (to a fixed point). A caller
  passing `&D` of a const object (or a field of one) is rejected (the write
  would be undefined; no build reports it). The local `d` is `p` itself
  (same slot), never assigned; a cast to another type or anywhere else is
  rejected (`cast_away`, `const_callers`).
- `&T[i]` (also `&T[i][j]`, `&T[i].f`) of a `static const` table, file or
  block scope, for a `const T *` in-parameter: the element is passed by
  value (`table_element`). The object is const, so the callee only reads it
  (C17 6.7.3p6), and the callee must read `*p` before anything else
  (`reads_first`: its statements before the first naming `p` without calls,
  that one reading `*p` or `p->m` unconditionally), so reading it at the
  call is not observable; an index outside the table is `ub` at the call,
  as the callee's read would be. Not for an out-parameter (does not
  compile) nor a cast-away one. Evidence: `handwritten/table_element_arg.c`
  (17 cases; one past the end is left out: only AddressSanitizer sees that
  read, which the harness does not count as undefined behaviour),
  `reject/table_element_*.c`.
- A pointer parameter is never null in the slice, with one exception: a
  `NULL` or `0` argument and every null test or pointer comparison are
  rejected (no null model), except a nullable out-parameter guarded by its
  callee. A top-level statement `if (!p) p = &d;` (or `p == NULL`,
  `p == 0`; the assignment alone, braces allowed), `p` an out-parameter not
  used by an earlier statement, `d` a local of the pointee's type declared
  alone by an earlier top-level statement and used nowhere else, makes `p`
  nullable. The guard and `d` are not translated; a call with `NULL` or `0`
  copies in `d`'s initial value and drops the copy-out, so the callee works
  on a fresh object holding `d`'s value, which is what C does with `d`. If
  `d` has no initializer its value is indeterminate, so a null argument is
  admitted only if the callee writes `*p` before any read on every path to a
  return (`pointee_written`: `*p = e;` writes; `*p op= e`, `*p`, `p->m` read;
  passing `p` on writes if that callee does so; an `abort();` path needs
  nothing); else the call is rejected naming the read. A constant
  initializer of `d` is copied in. `d` may also be declared with other
  locals (`int a, b, d;`) in any earlier top-level declaration; its
  declarator alone is dropped. Evidence:
  `handwritten/nullable_out_params.c`, `reject/nullable_*.c`.
- A test-and-write out-parameter: the callee writes `p` only as
  `if (p) *p = e;` (or `p != NULL`, `p != 0`; the assignment alone, braces
  allowed, `e` not mentioning `p`; an `else` branch not mentioning `p`,
  run exactly when `p` is null; also reversed, `if (!p) E else *p = e;`
  (or `p == NULL`, `p == 0`), `E` not mentioning `p`:
  `handwritten/test_and_write_else.c`, `reject/tw_else_*.c`), or `if (p) { ... }`, a block
  of other statements with exactly one top-level `*p = e;` and no other
  mention of `p` (`handwritten/test_and_write_blocks.c`,
  `reject/tw_block_*.c`), at any depth, with `p`
  mentioned nowhere else in the body, or nowhere else before a fallback guard
  `if (!p) p = &d;` (above) if it has one. Such a callee takes an extra
  boolean "present" parameter after the mutable globals. A null argument
  (`NULL`, `0`, `(T *)0`) passes false, and every guard's whole body is skipped, as in C
  (the copy-in is `d`'s initializer or a zero, and nothing is copied out). An
  `&x` argument, or a pointer parameter passed on, passes true, and the
  guard is always taken, with copy-in/copy-out as for any out-parameter. In
  the definite-write analysis (`pointee_written`) a guard is a write when
  present and is skipped when absent. With a null argument and a fallback
  without an initializer, only the paths after the fallback guard must write
  `*p` before reading it; with `&x` of an unassigned local `x`, every path
  must (`written_out_args`). Rejected: any other use of `p` (an unguarded
  `*p`, a read, passing it on, reassigning it), a guard whose test is not
  exactly a null test of `p` (`p && c`, a test of another parameter), a
  guard body that is not exactly `*p = e;` (`*p += e`, two statements), an
  `else` naming `p`, and a null test of `p` after its fallback guard. The
  `else` branch is translated as the `if (present)` statement's else, and
  the definite-write analysis takes it when absent. Evidence:
  `handwritten/test_and_write_out_params.c` (a 64-bit division with an
  optional remainder written on several paths, a 128-by-64 division, a
  struct pointee written in a loop, both shapes in one year-to-seconds
  function), `reject/tw_*.c`.
- A function returning one of its out-parameters, `T *f(..., T *p)` with
  every `return` either `return p;` or `return g(..., p, ...);` of a function
  `g` returning its own out-parameter where `p` is passed (a C library's
  reentrant conversion `struct tm *conv(t, struct tm *buf)`; to a fixed
  point), is a void function with copy-out (`ret_ptr_param`): the result is
  the caller's own object, which the caller already has. So a call is
  admitted only where its result is discarded (an expression statement,
  `(void)f(...)`) or returned on that way (`ret_ptr_calls`); `->`, `*`, a
  null test, a comparison, storing it and a comma operand are rejected, as
  is a function returning another pointer, one of two parameters, an
  in-parameter or a nullable one. Evidence:
  `handwritten/return_out_param.c` (14 cases: a seconds-to-broken-down
  split returned directly and through a checked wrapper, a scalar
  out-parameter returned and passed on, abort before the write, overflow
  after it), `reject/ret_ptr_*.c`.
- Such a function may also return a null pointer constant on some paths
  (`return NULL;`, `return 0;`), or `return g(..., p, ...);` of such a
  `g` (`ret_ptr_null`, to a fixed point): its result is either null or
  the caller's own object, so it is modelled as (present flag, out copy),
  the flag its `$out` field 0; the copy-out happens on every return, so
  writes through `p` before a null return stay visible, as in C. A caller
  may test the result against null (as a condition of `if`, a loop or
  `?:`, an operand of `!`, `&&`, `||`, a conversion to `_Bool`, `== NULL`
  or `!= NULL`), which is the flag; otherwise the rules above (discarded,
  or returned on). Comparing it with another pointer, `->`, storing it,
  arithmetic, a conversion to an integer and a function returning only
  null are rejected (`handwritten/return_out_param_or_null.c`,
  `reject/ret_null_*.c`).
- A function with pointer parameters is not a case function (a case passes
  values); it is tested through its callers.

Evidence: `handwritten/out_params.c` (49 cases: scalar, `_Bool` and struct
out-parameters, `const struct *` in-parameters, whole-struct `*p = *q`,
field out-arguments `&s.f` and `&p->f`, two out-parameters, passing on,
calls in conditions, initializers, returns, `for` steps and compound
assignments, undefined behaviour and `abort` after a write, an index outside
a member array through the pointer) and the `reject/out_*.c` near misses;
`handwritten/const_cast_away.c` (20 cases: a lazily filled cache behind
a const getter, through an alias, `->` and `*` casts, passed on, `&cd->m`
to an integer one, abort and ub after a write) and `reject/cast_away_*.c`;
`handwritten/const_struct_param.c` (21 cases: a `const struct *` divider
read in arithmetic, passed by `&local`, passed on, beside an out-parameter
of its type, an array field indexed through it) and `reject/const_struct_*.c`.

## Overflow builtins

`__builtin_add_overflow(a, b, r)`, `__builtin_sub_overflow` and
`__builtin_mul_overflow` (clang's documentation; C23's `ckd_add` and kin
are these, but `<stdckdint.h>` is outside the pinned `-std=c17`): `a op b`
is computed on the mathematical integers whatever the operands' types,
stored in `*r` wrapped modulo 2^N to `r`'s type, and the call's `_Bool`
value is whether the exact value does not fit. Never undefined. The C
library entries `c::add_overflow`, `c::sub_overflow`, `c::mul_overflow`
(`Lib/Std.lean` `overflowOp`) return the flag and the stored value; the
call runs before the rest of its statement and `*r` is assigned, as a
call with out-parameters (README, "Out-parameters"): `r` is `&D` of an
integer object (a variable, `.` fields of one, `*q`/`q->m`) or an
out-parameter `q` passed on; the builtin writes `*r` without reading it
(the definite assignment analyses count it a write); `D` is named nowhere
else in the statement but in `a` and `b`, which C evaluates first; not in
a loop condition or a conditional operand. Rejected: a `_Bool` result
(clang admits one), an array element, a global, a null result, the typed
forms (`__builtin_sadd_overflow`). Evidence:
`handwritten/overflow_builtins.c` (33 cases: a checked year offset, flags
and wrapped values of each operation, mixed signed and unsigned operands
with an `int16_t` and a `uint8_t` result, a field result, through a
helper's out-parameter, the result the operand's own object, `__int128`
and `uint64_t` results, overflow in arithmetic on the wrapped result is
`ub`), `Tests/Overflow.lean`, `reject/overflow_*.c`.

## Pointer walks

Block routines take `const T *src, T *dst, uint32_t n` and index them
within `n`. A pointer parameter indexed as `p[i]`, or passed to or from
such a parameter of another function (to a fixed point), is *walked*
(`walk_params`):

- **Model.** Its slot holds the record `$ptr` of a copy of the whole object
  it points into (a `seq`) and an offset (`i128`, so index arithmetic never
  wraps). `p[i]` is `a[o + i]`, `*p` is `a[o]`, `p->m` is `a[o].m`; the
  core's `seq` indexing makes every access outside the object `ub`. The
  length argument plays no part: C17 6.5.6p8 makes an access outside the
  object undefined, whatever the program believes its length is, and the
  sanitized build reports exactly that (AddressSanitizer's stack redzones:
  `stack-buffer-overflow`/`-underflow`, already counted as `ub`).
- **Arguments.** A whole local array `a` (decayed) passes it at offset 0;
  `&a[k]` at offset `k`, which must lie in `0..len` (`c::ptr_off`: a
  pointer may point one past the end, anything further is undefined even
  if never dereferenced, C17 6.5.6p8; the sanitized build reports the
  index); `&x` of a whole local variable or parameter passes the array
  `[x]` (C17 6.5.6p7: an object is an array of one element); a walked
  pointer is passed on with its offset. Only whole objects of automatic
  storage: the sanitized build sees no access outside a subobject (a
  member array, `&v.a` with `p[1]` reading `v.b`), and a global or a static
  table could also be reached by name; those, a member array through a
  pointer, a union member, a row of a nested array are rejected. The
  pointee may not hold a union or a bit-field.
- **Steps.** `p++;`, `p--;` (also prefix), `p += k;` and `p -= k;` as
  statements move the offset, checked to lie in `0..len` (`c::ptr_off`,
  as `&a[k]`); stepping outside and back is `ub` in the model though no
  build reports it (DIVERGENCES 12). `*p++`, `*++p`, `*p--`, `*--p` read
  or, as the target of `E = e;`, write the element at the old (postfix)
  or new (prefix) offset; the step runs before the rest of the statement
  like a compound assignment inside an expression (README "Limits",
  "Evaluation order"): not in a loop condition or a conditional operand,
  `p` named nowhere else in the statement (clang's `-Wunsequenced` also
  rejects most such programs), and as an operand it counts as a call for
  the unsequenced-operands check, except beside operations that may only
  be undefined (it can end only by undefined behaviour itself). `*p++ +=
  e`, a step's value as a pointer and `p + k` inside an expression
  (but for a comparison with an end pointer, below) are rejected.
- **In place.** The same array at the same offset (equal argument
  expressions without calls) for a walked `const T *in` and a walked `T
  *out`, `abs_q31(s, s, n)`, is admitted when the callee reads in lockstep
  (`walk_in_place`): `in` only as `*in++`/`*++in`, `out` only as the target
  of `*out++ = e;`, all in top-level expression or declaration statements
  of one block (no `goto` in the function, no label in the block), and in
  that block's order each write statement reads `*in++` at least as often,
  counting its own read, as there are writes up to and including it. Then
  the read offset is never behind the write offset, so every element read
  is still the value copied in. A read first, two writes per read, a read
  in a nested statement, reads split over two blocks, an indexed input,
  `*++out` and different offsets are rejected.
- **Byte buffers and output buffers.** A `const uint8_t *str` read within
  a length and a `char *a` written by index are walked parameters like any
  other; no construct is specific to them. A negative length is the
  program's own error path; a NUL-terminated scan is plain indexing, so a
  buffer without the terminator is read past its end (`ub`). String and
  character literals stay outside the slice.
- **End pointers.** A block-scope local `const T *end = p + n;` (also
  `p - n`, `n + p`, `T *`, `*const`; no storage class), `p` a walked
  pointer parameter and `T` its pointee type, holds an offset into `p`'s
  array, formed and checked like any walked pointer's (`c::ptr_off`:
  `0..len`, one past the end allowed, C17 6.5.6p8). It is used only in a
  comparison (`<`, `>`, `<=`, `>=`, `==`, `!=`) or a difference with `p`,
  `p + k`, `p - k` (each formed and checked too) or itself; both point
  into or one past the array `p` points into, so the comparison or
  difference (`ptrdiff_t`) is one of the offsets (C17 6.5.8p5, 6.5.6p9).
  A comparison or difference with a pointer into another array (another
  parameter, its end pointer) is rejected, as is any other use of `end`
  (dereferenced, indexed, stepped, assigned, passed, stored) and a
  comparison of two pointers without an end pointer. Forming `str + len`
  past one past the end is `ub` in the model; no build reports it unless
  a read past the array follows (DIVERGENCES 12)
  (`handwritten/pointer_end.c`, `reject/walk_end_*.c`,
  `walk_ptr_cmp_no_end.c`).
  It may also be declared without an initializer, `const T *end;`, and
  assigned exactly once, `end = p + n;` (the same forms and rules), as a
  statement of the function's outermost block with no label before it
  there (so never conditionally, in a loop, inside an expression or
  again through a backward goto); its slot is `declUninit` until then,
  and every use must follow the assignment on every path
  (`check_assigned`, "Uninitialised locals"; clang's `-Wuninitialized`
  rejects the plain cases first). A second assignment, an assignment
  elsewhere or after such a label, and an assignment of an end pointer
  initialised at its declaration are rejected
  (`handwritten/pointer_end_assigned.c`, `reject/walk_end_assigned_*.c`, `walk_end_used_before*.c`,
  `walk_end_init_reassigned.c`).
- **Pointers into static const tables.** A block-scope local `const T
  *ip = t[i];` (a row of a multidimensional `static const` table, decayed;
  also a whole one-dimensional table `t`, or `&t[k]` / `&t[i][k]`), no
  storage class, `T` the element type, is a walked pointer whose array is
  the row's value (`table_pointers`): used like a walked `const T *`
  parameter (`ip[k]`, `*ip`, `ip->m`, steps, an end pointer, passed on to
  a walked in-parameter); read-only (the table is const; a cast to `T *`
  is rejected). The row is the array object the pointer points into (C17
  6.5.2.1p3-4), so an access outside the row is `ub` even where the table
  holds an element there; no build reports that, and AddressSanitizer's
  report past the table's end is not counted as undefined behaviour by
  the harness, so the corpus leaves those cases out (DIVERGENCES 13).
  Rejected: assigning, comparing, copying, returning the pointer, a null
  test, a pointer into a mutable global or into a member array, another
  element type, a storage class (`handwritten/table_pointer.c`,
  `reject/table_ptr_*.c`).
- **Copy-out.** A `T *` walked parameter copies its array back at every
  return, so it follows the out-parameter rules (README "Out-parameters"):
  the call is hoisted, and its object may be named nowhere else in the
  statement (no second argument into the same array, `cp(a, a, n)` and
  `two(a, &a[0])` rejected; no read beside the call). The in/out
  same-object exception (`reads_before_write`) and the definite-write
  analysis (`pointee_written`) do not apply to walked parameters.
- **Rejected.** Storing, returning, comparing or subtracting a walked
  pointer (but for end pointers, above), casting it (also cast-away const, and to a byte pointer), `sizeof
  p`, null tests (so no nullable buffer with a "none" length), a
  pointer to a pointer, `&p[i]` passed on, a walked pointer as an overflow
  builtin's result, an `unsigned __int128` index or `&a[k]` offset (its
  values above the `i128` offset's range would wrap).

Evidence: `handwritten/pointer_walk.c` (28 cases: a saturating
absolute-value block routine `while (blkCnt > 0U) { in = *pSrc++; *pDst++ =
...; blkCnt--; }` into another array, in place, in place from an interior
offset, with a length one too long; two reads per write in place; a
backwards walk with `*--p` from one past the end; `p++`, `p += k`, `p -= 1`
then an index, inside and outside the object; a stepped pointer passed on,
to an array and to a scalar (one past its end read: `ub`); abort after
writes; one past the end of a scalar, never dereferenced),
`handwritten/pointer_bytes.c` (27 cases: a UTF-8 decoder
`iterate(const uint8_t *str, long len, int32_t *dst)` reading `str[0..3]`
under length checks, each length class, overlong and surrogate forms, a
length past the buffer, a single byte passed as `&b`, two code points at
consecutive offsets; a NUL-terminated scan with and without the
terminator), `handwritten/pointer_out_buffer.c` (12 cases: an
unsigned-to-decimal routine writing `a[0..len-1]` into a buffer large
enough, too short by one digit, and two numbers into one buffer at an
offset, overflowing by one byte), `handwritten/pointer_index.c` (43 cases: a fill at offset `k`
with in-range and out-of-range lengths and offsets, one past the end
formed but not dereferenced, `&x` with length 1 and 2, negative indices
from an interior offset, `*p` at an offset (one past the end formed, read: `ub`),
an unsigned index, struct elements with `p[i].m`,
`p->m` and `(*p).m`, a walked pointer passed on, a byte buffer guarded by
its length, abort and signed overflow after writes; every
out-of-bounds case `ub` in the sanitized build), `reject/walk_*.c`.
Mutants: the offset ignored, the copy-out dropped, `c::ptr_off`
unchecked and without one past the end, any object passed, a walk's
pointers unchecked, postfix as prefix, `-=` as `+=`, the in-place rule
without its order, with a nested read, with `*++out`, at any offset, and
dropped.

## Gaps

Outside the slice, each a rejection naming it: pointers other than
out-parameters and walked pointer parameters (above) and everything they
bring (pointer values, arithmetic other than indexing a walked pointer,
null, array parameters, strings), character literals, floating
point, `goto` into a block or past a declaration and computed goto (below,
"goto"), a `case` label inside a nested statement of a
`switch` body, `enum` outside file scope, block-scope `typedef`,
unions beyond the shape below, bit-fields other than `signed int`/`unsigned int` ones (plain `int`
bit-fields too: their signedness is implementation-defined), global variables that are `extern`, thread-local, qualified
(other than `static const`) or whose address is taken, `static`
locals other than `static const` objects, `_Alignof` (`sizeof` is in the slice: a `size_t` constant of the
pinned target's layout, its operand without side effects), compound literals, multidimensional arrays other than `static const`
objects, the C library
except `abort()` (no I/O: `exit` and `printf` are rejected), compiler builtins other
than `__builtin_clz`, `__builtin_clzl`, `__builtin_clzll`, `__builtin_ctz`,
`__builtin_ctzl`, `__builtin_ctzll` (zero is `ub`, `handwritten/builtins.c`),
`__builtin_expect(e, c)` (a hint: its value is `e` converted to `long`, `c`
an integer literal with no effect, any other `c` rejected;
`handwritten/builtin_expect.c`, `reject/builtin_expect_*.c`) and the
overflow builtins (below), function pointers,
`inline` with external linkage (`static inline` is an internal function), attributes, recursion. A pointer-free immutable-array parameter could be
erased to a `seq` without a core change but is not in this slice.

Not in this slice's scope: a program generator, a trusted suite (c-testsuite
and gcc-torture `execute/` are candidates), proofs.

The pinned release archive (`oracle.toml` `tarball`, sha256 `4a8c4b07...0ed2`)
runs every gate with the sanitizers. Another installation is named by `LEANSEM_C` (the clang binary) or
`LEANSEM_C_TOOLCHAIN` (a TOML profile of it); by default `clang` on PATH. Each
must print the pin's version.
