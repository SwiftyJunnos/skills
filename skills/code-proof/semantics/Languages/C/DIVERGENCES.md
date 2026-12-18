# C divergences

Every disagreement between the Lean semantics (with the frontend) and the pinned
clang found so far: program, both outcomes, cause, fix. One is open, by design:
the harness fuel (below).

## Open: long loops exceed the harness fuel (loud, never dropped)

- Program: `int f(int n) { for (int i = 0; i < n; i++) {} return 7; }`
  with case `f [2000000]`; measured threshold: `f [900000]` agrees, `f [999990]`
  diverges.
- Outcomes: clang `OK 7` (all three builds); Lean `FUEL`.
- Cause: the interpreter is structurally recursive on fuel and each loop
  iteration nests one level; the harness passes `hooks.FUEL` = 1 000 000.
- Fix: none in the semantics (a fixed fuel is how every language's harness runs
  the kernel-evaluable interpreter; raising it trades against the Lean run time,
  measured 2 000 000 iterations in 128 s). The driver reports the divergence
  (`hooks.undecided` drops `FUEL` only against an oracle `TIMEOUT`), the README
  states the limit, and the corpus stays below it.

## Found while building the slice

### 1. Unsequenced calls were accepted (frontend)

- Program: `reject/unsequenced_calls.c` (`return g(a) + g(-a);`, `g` aborts on a
  negative argument), and `reject/call_beside_overflow.c` and four more (since
  admitted, README "Pure calls": `handwritten/grown_call_beside_index.c`,
  `grown_args_unsequenced.c`, `grown_init_list_order.c`,
  `grown_store_index_call.c`).
- Outcomes: the programs were translated; no case was run, but the core
  evaluates left to right while C leaves the order unspecified (which abrupt end
  wins could differ between builds).
- Cause: the translated call expression lost its "contains a call" mark, so the
  frontend's order check never saw a call.
- Fix: calls are marked; the six programs were then rejected for
  "unsequenced ..." (they ran as `reject-missing` before the fix).

### 2. A constant index was treated as failing (frontend, over-rejection)

- Program: `handwritten/order.c` `const_index` (`v[2] = check(a);` with `int v[3]`).
- Outcome: rejected for its evaluation order, although `v[2]` cannot fail.
- Fix: an index that is an `int` literal inside the array's length is not an
  operation that may fail; `order.c` covers it (agree).

## Found by review

### 3. A comment inside a directive hid a macro from the harness (harness)

- Program: `int f(void) { return 7; }`, `# /* c */ define f g`,
  `int g(void) { return 9; }`, case `f []` (now `reject/directive_comment.c`).
- Outcomes: clang `OK 9` in all three builds; Lean `OK 7`.
- Cause: the frontend stripped comments before reading directives, the harness
  found macros with its own regex on the raw text, so it wrote no `#undef f`
  and its call of `f` ran `g`.
- Fix: the frontend returns the macro names it read and the harness `#undef`s
  exactly those (`--sigs`); a comment on a directive's line, a carriage return
  and other control characters are rejected (`reject/directive_*.c`,
  `carriage_return.c`, `form_feed.c`).

### 4. Many cases overflowed the harness's stack, reported as `EXC ub` (harness)

- Program: `struct big { int a[4096]; int b[4096]; int c[4096]; int d[4096]; };`,
  `int f(struct big x) { return x.a[0]; }`, 129 cases `f [[[7],[],[],[]]]`.
- Outcomes: clang `EXC ub` (the sanitized run: ASan stack-overflow; O0 SIGSEGV,
  O2 `OK 7`); Lean `OK 7`.
- Cause: the harness's `main` held every case's arguments in one frame (8.1 MiB
  over the 8 MiB stack), and any sanitizer report counted as `EXC ub`, checked
  before the builds were compared.
- Fix: one `noinline` function a case (the harness frame is one case's); only
  reports of undefined behaviour are `EXC ub`, any other a harness error naming
  every build's outcome (README, "Stack"). Evidence:
  `handwritten/harness_cases.c` (210 cases, seven 64 KiB arguments) agrees.

### 5. Deep type nesting made the Lean case runner stuck (frontend)

- Program: `struct t0 {int x;}; struct t1 {struct t0 x;}; ... struct t1000`,
  `struct outer { struct t1000 a[1]; };`, `int f(struct outer a) { return 7; }`,
  case `f [[[]]]`.
- Outcomes: Lean `STUCK case argument outside the parameter type of f` (fuel
  1000 of the argument conversion); clang `OK 7` with a 64 MiB compiler stack,
  a clang crash at the default one.
- Cause: no frontend bound on type nesting or struct count (a comment in
  `Semantics/Run.lean` claimed one).
- Fix: `MAX_TYPE_DEPTH` = 64 and `MAX_STRUCTS` = 200 in the frontend,
  `C.typeFuel` = 100 checked against the first by `features_test.py`
  (`handwritten/bounds_types.c`, `bounds_structs.c`, `reject/type_depth.c`,
  `too_many_structs.c`).

### 6. Large case arguments failed Lean elaboration (harness)

- Program: `struct leaf { int a[16]; };`,
  `struct box { struct leaf a[512]; };`,
  `int f(struct box v) { return v.a[511].a[15] + v.a[0].a[0]; }`, one case with
  all 512 leaves given (leaf k all k); also 1024 leaves.
- Outcomes: clang `OK 511` (all three builds); Lean none: `lean failed: maximum
  recursion depth has been reached` at the case's `#eval`, so the program was
  an `error` row and none of its cases were checked (loud, not a wrong value).
  1024 leaves: clang `OK 1023`, the same error.
- Cause: the translation raises `maxRecDepth` inside its `namespace T`, so the
  option ends at `end T`; `hooks.lean_prepare` appended the case `#eval`s after
  it at Lean's default depth, which a 512-element argument literal exceeds.
- Fix: `lean_prepare` raises `maxRecDepth` again after the translation.
  Evidence: both programs agree;
  `handwritten/bounds_args.c` (fully populated 64 KiB arguments, one returned
  whole) agrees, and was an `error` before the fix.

### 7. Sanitizer UB hid the other builds' outcomes (harness, observability)

- Program: `int quot(int a, int b) { return a / b; }` (`handwritten/ints.c`),
  cases `quot [1,0]` and `quot [-2147483648,-1]`.
- Outcomes: clang O0 `CRASH SIGFPE`, O2 an arbitrary value (`OK -560435168` in
  one run, another in each build), san `EXC ub`; the oracle line was
  `EXC ub`, Lean `EXC ub`: agreement, with the O0/O2 disagreement discarded.
- Cause: `run_oracle` returned `EXC ub` before comparing the builds and kept
  nothing else. The verdict was right (C17 6.5.5p5: undefined), but the pin
  requires every mode disagreement to be surfaced, never discarded.
- Fix: positive sanitizer evidence still decides (`EXC ub`, the existing UB
  cases unchanged), and the line now carries every build's outcome,
  `EXC ub [O0=CRASH SIGFPE|O2=OK -1104813936|san=EXC ub]`; the driver compares
  `EXC ub` (`hooks.split_outcome`) and lists the note in the `agree` row
  (`oracle_notes`). Without a UB report any disagreement is `MODES`. Evidence:
  `features_test.py` checks `case_outcome`/`split_outcome` on each shape;
  the driver keeps a note on `agree` and shows it on `diverge`;
  `handwritten/ints.c` agrees with 14 notes, 4 of them O0 SIGFPE
  against an O2 value.

## Found by mutation fuzzing

### 8. A `_Bool`-typed array subscript crashed the frontend

- Found by mutating the conformance programs (an index variable's type changed
  from `int` to `_Bool`): `handwritten/aggregates.c` (two mutants) and
  `handwritten/order.c` (one).
- Program: `handwritten/bool_subscript.c` (`bool b = k > 0; return a[b];`, an
  assigned element `a[b] = 7`, `a[b] += 5`, `a[b]++`, an element of a `_Bool`
  array as the index, `a[!b]`).
- Outcomes: clang `OK 10` / `OK 20` for `read_index [0]` / `[5]`; the frontend
  crashed (`RuntimeError: internal: ('bool',) used as int`), so the program was
  an `error` instead of a translation or a rejection (policy 1).
- Cause: `a[b]` is `*(a + b)` and `+` promotes a `_Bool` operand to `int`
  (C17 6.5.2.1p2, 6.3.1.1p2), but clang's AST carries no cast on an index, and
  `as_int`, called on it by the subscript paths, converted a promoted bool
  (`pbool`) only.
- Fix: `as_int` promotes a `_Bool` as it does a `pbool` (`conv .i32`, 0 or 1).
  `bool_subscript.c` agrees (11 cases); the mutant `fe-bool-index-zero`
  (`Conformance/mutants.py`, the first C mutant), which reads every `_Bool`
  index as 0, is killed by it.

## Divergences the design rules out (no program can show them)

- Stack overflow: the oracle runs with an 8 MiB stack; the frontend's static
  bound and the one-case harness frame (README, "Limits") keep every accepted
  case far below it, and a stack-overflow report is a harness error, never an
  outcome. Never Lean OK against an oracle stack overflow.
- Uninitialised reads, unsequenced side effects: invisible to the sanitizers;
  rejected by the frontend, so never Lean `ub` against an oracle value.
- Compiler-mode disagreement without a UB report: surfaced as `MODES ...`,
  which no Lean outcome equals; none occurred in the corpus. With a UB report
  the builds' outcomes are undefined; they are shown in the `EXC ub [...]` note
  (7), never compared.

## Found while adding the integer types, typedef, `<<` and `static const` tables

### 9. A build of an undefined case printed bytes that are not UTF-8 (harness)

- Program: `handwritten/shifts.c`, case `i128shl [1,127]` (and the other
  128-bit undefined cases).
- Outcomes: the sanitized build reports undefined behaviour (`EXC ub`); the O2
  build's printer, given a value the optimiser left undefined, wrote a byte
  that is not UTF-8, and the harness crashed decoding it (an `error` row, no
  outcome).
- Cause: `hooks.run_one` decoded each run's output strictly as UTF-8.
- Fix: decode with replacement (`errors="replace"`): the outcome of such a
  build is only a note of an `EXC ub` line, never compared.

## Found while adding unions

### 10. A read of union bytes never written (model stricter than C, by design)

- Program: `union { uint64_t all; struct { uint32_t low, high; } s; } r;
  r.s.low = lo; return r.all;` (`high` never written), case `lo = 1`.
- Outcomes: clang `MODES O0=OK 140728898420737|O2=OK 1|san=OK 140733193388033`
  (the bytes are unspecified, C17 6.2.6.1p6-7; each build reads whatever is
  there); Lean `EXC ub`.
- Cause: the model makes a read of a byte never written `ub` (`CLib.uget`),
  stricter than C, which only leaves the value unspecified; no build reports
  it, and the builds disagree.
- Fix: none in the model (a value would be a guess, and `ub` is the sound
  over-approximation: a proof that a program has no `ub` also proves it reads
  no unspecified union byte). The conformance corpus has no such case;
  `Tests/Unions.lean` checks that the read is `ub`, never a value. The same
  holds for the bytes outside a member after a store to it (6.2.6.1p7), and
  for the padding bytes of a struct member after a store into it or into
  one of its fields (6.2.6.1p6, `c::uclear`): `union { mixed_t m; uint32_t
  w[3]; } u; u.w[0] = 0xffffffff; u.m.tag = tag; return u.w[0];`
  (`mixed_t` = `{ uint8_t tag; uint32_t v; uint16_t w; }`), case `tag = 7`:
  clang `OK 4294967047` in every build (the padding bytes kept), Lean
  `EXC ub`.

## Found by review of the in- and out-argument rule

### 11. A file-scope loop counter passed as the elementwise counter (frontend)

- Program: `reject/inout_global_counter.c`: `bump(&r, &r)` with `bump`
  copying `src->v[i] + 1` to `dst->v[i]` in `for (i = 0; i < 4; i++)`, `i`
  a file-scope `int`, and a callee in the body setting `i` back to `-1`
  once when it is 1; case `h [1]`.
- Outcomes: clang `OK 3012` in every build (the replayed iterations read
  the elements already written through `dst`); Lean `OK 2011` (the
  copied-in `src` still held the old values).
- Cause: `loop_counter` checked only that the counter is a `VarDecl` of a
  signed type that the condition and body only read; a callee can write a
  global, so iterations may repeat an index and a read of `*in` follows a
  write of the same element.
- Fix: the counter must be a block-scope automatic object of the function
  (a `VarDecl` inside its body without a storage class); the program is
  now a rejection program, and the mutant `fe-inout-counter-global` (the
  check removed) is killed by it.

## Found while adding pointer walks

### 12. A walked pointer stepped outside its object and back (model stricter, by design)

- Program: `static int g(const int *p, int k) { p += k; p -= 3; return
  p[0]; }` called with `int a[4]`, case `k = 5` (the pointer is formed at
  `a + 5`, past one past the end, then brought back to `a + 2`).
- Outcomes: clang `OK 3` in every build (no build checks pointer
  arithmetic on a pointer parameter: `-fsanitize=pointer-overflow` sees
  only wrapping of the address); Lean `EXC ub`.
- Cause: C17 6.5.6p8 makes forming `a + 5` undefined whether or not it is
  dereferenced; the model checks every pointer a walk forms
  (`c::ptr_off`), and the sanitized build does not.
- Fix: none in the model (it is C's rule; a value would accept a program
  whose behaviour is undefined). The conformance corpus has only steps
  that the access after them makes `ub` anyway (`pointer_walk.c`
  `skipped [4, 0]`), and `&a[k]` with `k` outside `0..len`, which the
  sanitized build's typed bounds check does report (`pointer_index.c`
  `fill_at [0, 5]`); `Tests/PtrOff.lean` checks `ptrOff` directly.
- The same holds for end pointers and `p + k` in a comparison (README,
  "Pointer walks"): `const uint8_t *end = str + len;` with `len` past the
  array, or `if (p + skip <= end)` with `skip` past it, is `EXC ub` in
  Lean and a value in every build when nothing reads past the array
  (measured while adding them: `pointer_end.c`'s `dec [240,159,152,128,5]`
  clang `OK 40128512`, `dec [65,0,0,0,6]` `OK 10000065`, `sum8 [1,2,8,9]`
  `OK 3608`, `sum8 [1,2,-1,0]` `OK -1`; Lean `EXC ub` for each). Those
  cases are not in the corpus; `sum8 [1,2,9,0]`, which then reads past
  the array, is. The same for an end pointer assigned after its
  declaration (`end = p + n;`): `pointer_end_assigned.c`'s `backs
  [1,2,3,3,4]` (forming `p - 4` before the array) is clang `OK 0`, Lean
  `EXC ub` (measured); left out of the corpus.

## Found while adding pointers into static const tables

### 13. A row pointer read outside its row, or past the table (unobserved by the oracle)

- Program: `static const int32_t mon_days[2][12] = {...}; int32_t
  month_len(int32_t leap, int32_t mon) { const int32_t *ip =
  mon_days[leap]; return ip[mon]; }` (`handwritten/table_pointer.c`
  shape), cases `month_len [0,12]` (row 0's element 12, which is row 1's
  element 0) and `month_len [1,12]` (one past the whole table).
- Outcomes: `[0,12]`: clang `OK 31365` in every build, Lean `EXC ub`;
  `[1,12]`: O0 and O2 values, the sanitized build an AddressSanitizer
  `global-buffer-overflow` report, which the harness classifies as a
  harness error (only stack-buffer reports are `EXC ub`,
  `hooks.ASAN_UB`); Lean `EXC ub`. Likewise `month_len [0,-1]` (`MODES`,
  no report), `month_day [2023,365]`, `day_of_year [2024,14,1]`,
  `days_from [0,11,2]`, `span_of [0,2]` and a row index past the table
  through a function the case does not inline (`month_len [2,0]`, global
  overflow at the read).
- Cause: C17 6.5.6p8 and J.2 make an access through a pointer into one
  row outside that row undefined even where the table holds an element
  (the standard's `a[1][7]` example); no build checks it (the typed bounds
  check sees only the declared indices of `t[i][j]`, not `ip[k]`), and the
  harness's classification does not count a global-buffer-overflow as
  undefined behaviour.
- Fix: none in the model (C's rule; a value would accept an undefined
  program). The corpus leaves those cases out: every case of
  `table_pointer.c` accesses within the row, or makes the row index
  itself fall outside the table where UBSan reports it (none at present),
  or forms a pointer past one past the row's end and reads nothing (`days_from [1,13,0]`
  is `&t[1][13]`, reported by the typed bounds check). Counting
  AddressSanitizer's global-buffer-overflow as `EXC ub` (`hooks.ASAN_UB`,
  an oracle file that needs maintainer review) would admit the past-the-table cases:
  an open decision.

