# C frontend: the classification of the pinned clang's whole AST

Every node kind of clang 21.1.0 (the pin, `Languages/C/oracle.toml`) has a verdict
here. The kinds are not chosen by hand: `kinds.py` reads them by program from the
pinned installation's own TableGen headers (`<prefix>/include/clang`), and
`Conformance/features_test.py` checks that the table below is exactly
`python3 Languages/C/Frontend/kinds.py --markdown`, that the frontend dispatches on
exactly the handled kinds, and that every rejection program is rejected for its
reason.

| Category | Source | JSON `"kind"` spelling | Count |
|---|---|---|---|
| stmt | `AST/StmtNodes.inc`: concrete statements and expressions | class name (`IfStmt`, `CallExpr`) | 256 |
| decl | `AST/DeclNodes.inc`: concrete declarations | class name + `Decl` (`FunctionDecl`) | 90 |
| type | `AST/TypeNodes.inc`: concrete types | class name + `Type` (types are read from `qualType` strings; the kinds only classify) | 59 |
| comment | `AST/CommentNodes.inc` | class name (`FullComment`) | 12 |
| cast | `AST/OperationKinds.def` `CAST_OPERATION` | `"castKind"` | 69 |
| binop, unop | `AST/OperationKinds.def` `BINARY_OPERATION`, `UNARY_OPERATION` | `"opcode"` spelling (`++`: `PostInc`/`PreInc` by `"isPostfix"`) | 33, 14 |
| attr | `Basic/AttrList.inc` (one bulk group) | name + `Attr` | 443 |

Verdicts: **handled** (translated; `c2lhl.py` dispatches on exactly these),
**ignored** (no meaning: documentation comments), **rejected** (exit 3 with
`REJECT <reason> (<kind>, line N)`). Bulk groups share one reason: every C++,
Objective-C, OpenMP, OpenACC, CUDA, HLSL, SYCL and Microsoft node, every GNU/Clang
extension, and all attributes.

A handled kind is accepted only in the shapes `c2lhl.py`'s docstring lists; any
other shape of it is a rejection naming the construct. In particular:

- `FloatingLiteral` (type `double` only), casts `IntegralToFloating` and
  `FloatingToIntegral`: the `double` slice (IEEE binary64 over FloatLib, `Lib/F64.lean`):
  scalar locals, parameters and out-parameters, `+ - * /`, the comparisons, `?:`, `fabs`,
  `floor`; no `float`/`long double`, arrays, struct fields, case signatures, unary minus,
  compound assignment or condition of type `double` (`reject/double_*.c`).

- `ImplicitCastExpr`/`CStyleCastExpr`: only the handled cast kinds, and
  `IntegralCast` only between integer types (and from `_Bool`; modulo 2^N, the
  pinned clang's choice for a signed target too: `.conv k`), never of a
  literal whose type is not `int` to a signed type that cannot hold all of its
  type's values (`return 0x80000000;`, `f(1u)` for an `int`, `int m = -2147483648;`:
  rejected, write a cast; in a `static const` initializer a literal of an
  unsigned type is admitted, folded modulo 2^N: HW `const_unsigned_literal.c`,
  R `static_const_long_literal*.c`, `static_const_ulong_in_table.c`; so it is
  as the whole initializer or assigned value `=` of an object when its value
  fits in the target's width, `FnCtx.init`, `fits_bits`: HW
  `assigned_unsigned_literal.c`, R `assign_long_literal.c`,
  `assign_unsigned_literal_wide.c`, `assign_ulong_literal_to_int.c`,
  `init_negated_long_literal.c`, `return_unsigned_literal.c`,
  `arg_unsigned_literal.c`),
  `IntegralToBoolean` only to `_Bool`; `ToVoid` only as a statement
  `(void)e;` (`e` evaluated, its value discarded, C17 6.3.2.2: `(void)0`,
  `(void)x`, `(void)f(x)`, also a call with out-parameters; `e` keeps the
  expression rules, no assignment or `++` in it; a cast to void inside an
  expression, a `?:` statement of void branches and a cast statement to any
  other type are rejected; HW `void_casts.c`, R `void_cast_*.c`,
  `int_cast_stmt.c`); `ArrayToPointerDecay` only directly under `ArraySubscriptExpr` of a
  declared array, `FunctionToPointerDecay` only as a direct callee,
  `BuiltinFnToFnPtr` only as the callee of the overflow builtins (below), `__builtin_clz`, `__builtin_clzl`,
  `__builtin_clzll`, `__builtin_ctz`, `__builtin_ctzl`, `__builtin_ctzll`
  (the C library entries `c::clz`, `c::ctz`, `Lib/Std.lean`: an `int`, the
  leading or trailing zero bits of the argument clang converted to the
  builtin's unsigned parameter type; an argument of zero is undefined,
  clang's documentation, which the sanitized build reports),
  `__builtin_expect(e, c)` (its value `e` converted to `long`, `c` an
  integer literal, possibly negated, with no effect: `FnCtx.builtin_expect`;
  any other `c` rejected; HW `builtin_expect.c`, R `builtin_expect_*.c`),
  every other
  builtin rejected naming it; HW `builtins.c`; R `builtin_*`; and the
  overflow builtins `__builtin_add_overflow`, `__builtin_sub_overflow`,
  `__builtin_mul_overflow` (`c::add_overflow` ..., exact arithmetic, the
  result wrapped to `*r`'s integer type, the flag whether it did not fit;
  `r` an `&D` of an integer object or a pointer parameter, written like
  an out-argument: `builtin_overflow`, `overflow_result`; README "Overflow
  builtins"; HW `overflow_builtins.c`, R `overflow_*.c`);
- `UnaryOperator` `++`/`--` of an integer object also inside an expression
  (`FnCtx.e_incdec`: hoisted like a compound assignment, below, with its
  rules; the value the old one for postfix, the new one for prefix; HW
  `incdec_in_expr.c`, R `incdec_*.c`); calls of loop-free functions
  without pointers, globals or `abort` (`ub_only`) may stand side by side
  as operands (README "Pure calls"; HW `pure_calls.c`, R `pure_calls_*.c`);
  `BinaryOperator` `=`: only as expression
  statements, and `=` of an integer or `_Bool` object inside the controlling
  expression of an `if`, `switch`, `while` or `for` outside a `?:` branch
  or comma operand (`FnCtx.e_assign`, `Stmts.cond_parts`: hoisted before the rest of
  the expression like a compound assignment, a loop's before each test;
  then no call with out-parameters or compound assignment in a loop
  condition; in a `&&`/`||` right operand the operator becomes statements
  running the assignment only when C evaluates that operand,
  `FnCtx.e_logical`; HW `assign_in_condition.c`, `assign_in_logical.c`,
  R `cond_assign_*.c`); `CompoundAssignOperator` as a statement and inside an
  expression (`a += (b >>= 2)`): hoisted before the rest of its statement
  into a temporary holding the stored value (C17 6.5.16p3), as a call with
  out-parameters is, so rejected in a loop condition, a `&&`/`||` right
  operand, a `?:` branch or a comma operand, and when its object (the
  variable it is part of: an element or a field counts as the whole) is
  named anywhere else in the statement (clang's -Wunsequenced misses
  elements and fields); an operand for `unsequenced` like a call; HW
  `compound_subexpr.c`, R `compound_sub_*.c`; `CallExpr`: the file's functions, `abort()` and the builtins above;
- `UnaryOperator` `*` and `&`, `PointerType`: only for out-parameters
  (README, "Out-parameters"; the C++ frontend's approach, copy-in/copy-out):
  a parameter `T *p` (out) or `const T *p` (in, by value), `T` an integer
  type, `_Bool` or a struct, used only as `*p`, `p->m` or passed on to a
  pointer parameter; `&D` only as an argument for a pointer parameter, `D` a
  variable or parameter, `.` fields of one, or `*q`/`q->m`; a null pointer
  argument (`NULL`, `0`) only for a nullable out-parameter, guarded at the
  top of its callee by `if (!p) p = &d;` (`find_guards`: the guard and `d`
  untranslated, a null argument copies in `d`'s constant initializer, or,
  without one, is admitted only if the callee writes `*p` before reading it
  on every path, `pointee_written`; no copy-out; HW `nullable_out_params.c`,
  R `nullable_*.c`; `d` may be one declarator of an earlier top-level
  declaration), or for a test-and-write out-parameter, used only as
  `if (p) *p = e;` (also `p != NULL`, `p != 0`, braces, or a block with
  other statements and exactly one top-level `*p = e;`, at any depth, before
  any fallback guard: a trailing boolean "present" parameter, false for a
  null argument, which skips each such guard's whole body and runs its
  `else` branch, which may not name `p`; also reversed, `if (!p) E else
  *p = e;`; HW `test_and_write_out_params.c`, `test_and_write_blocks.c`,
  `test_and_write_else.c`, R `tw_*.c`).
  A null argument other than `0`, `NULL` or `(T *)0` (`(T *)(1 - 1)`) is
  rejected (R `null_arg_const_expr*.c`). Rejected, each
  naming the case: any other null pointer argument, any other null test or
  comparison of a pointer, pointer arithmetic and `p[i]` (but `p[i]` of a
  walked pointer parameter: README "Pointer walks", `walk_params`; the
  parameter a record of a copy of the whole object and an offset, every
  access checked against the object, `&a[k]` checked by `c::ptr_off`; its
  argument a walked pointer, a whole local array `a` or `&a[k]`, or `&x` of
  a whole local; copied out like an out-parameter; HW `pointer_index.c`, R
  `walk_*.c`; stepped by `p++`, `p += k`, `p -= k` as statements and
  `*p++`, `*--p` hoisted like a compound assignment, the same array in
  and out only in lockstep, `walk_in_place`: HW `pointer_walk.c`; byte
  buffers read within a length and output buffers written by index: HW
  `pointer_bytes.c`, `pointer_out_buffer.c`; an end pointer local
  `const T *end = p + n;` of a walked `p`, an offset into its array,
  compared with or subtracted from `p`, `p + k`, `p - k` or itself only,
  `end_pointers`, `FnCtx.e_ptr_cmp`: HW `pointer_end.c`, R `walk_end_*.c`;
  also `const T *end;` and exactly one `end = p + n;` as a statement of
  the function's outermost block with no label before it, every use after
  it (`check_assigned`): HW `pointer_end_assigned.c`, R
  `walk_end_assigned_*.c`, `walk_end_used_before*.c`;
  a local `const T *ip = t[i];` into a `static const` table, a walked
  pointer over the row's value, read-only: `table_pointers`, HW
  `table_pointer.c`, R `table_ptr_*.c`),
  assigning, storing
  or returning a pointer, a pointer local, field or result (but
  `T *f(..., T *p)` returning its out-parameter `p`, directly or through
  another such function, a void function with copy-out whose callers only
  discard or return on the result: `ret_ptr_param`, `ret_ptr_calls`; HW
  `return_out_param.c`, R `ret_ptr_*.c`; one that also returns `NULL` on
  some paths a (present flag, copy-out) whose callers may also test the
  result against null, the `PointerToBoolean` cast or `== NULL` of such
  a call admitted: `ret_ptr_null`, HW `return_out_param_or_null.c`, R
  `ret_null_*.c`), `&` of an array
  element (but `&T[i]` of a `static const` table for an in-parameter that
  reads it first: its value, `table_element`, `reads_first`; HW
  `table_element_arg.c`, R `table_element_*`), of a `static const` object
  or of a pointer, `&` anywhere else, a
  pointer to a pointer, to `void`, to an array or to a `volatile` type, an
  array parameter, `restrict` and `volatile` pointers (but `T *const p`
  and `const T *const p` are `T *p` and `const T *p`, the parameter object
  const: HW `const_pointer_params.c`, R `restrict_pointer_param.c`,
  `volatile_const_pointer_param.c`, `const_pointer_*.c`), an out-argument's object
  named anywhere else in its statement (the same object twice, a field and
  its struct, an in- and an out-argument, a read beside the call; but the
  call's own by-value arguments without calls may name it: HW
  `out_arg_by_value.c`, R `out_byval_*`; and the same `&D` as a `const T *`
  in-argument when the callee reads each part of `*in` before writing it
  through `out`, `reads_before_write`, `loop_counter`: HW
  `in_out_same_object.c`, R `inout_*`), and a call
  with out-parameters in a loop condition, a `&&`/`||` right operand or a
  `?:` branch. A `CStyleCastExpr` `NoOp` from a `const T *` parameter to
  `T *` (same `T`) is admitted as the initializer of a local alias
  `T *d = (T *)p;` and as the base of `->`/`*`: `p` becomes an
  out-parameter (C17 6.7.3p6: defined when the object is not const), and
  so does a caller's `const T *q` passed on to it; passing `&D` of a const
  object to such a parameter is rejected (undefined); a cast to another
  type, `volatile`, assigning the alias, a `static` alias, returning the
  cast rejected; HW `out_params.c`, `const_struct_param.c`,
  `const_cast_away.c`; R `out_*.c`, `cast_away_*.c`,
  `const_struct_*.c`,
  `array_param.c`, `address_of.c`;
- `UnaryExprOrTypeTraitExpr`: only `sizeof` (`_Alignof` rejected), of a type
  name or an expression of a slice type (integer, `_Bool`, struct or
  constant-length array, through typedef names), an integer constant of type
  `size_t` (`unsigned long`) whose value is the type's size on the pinned
  target (x86-64 LP64, struct fields aligned, trailing padding), in
  expressions and constant initializers; the operand is never evaluated
  (C17 6.5.3.4p2). Rejected: a variable length array operand (its operand
  would be evaluated), an operand with side effects (a call, `=`, a compound
  assignment, `++`/`--`), a type holding a bit-field, a pointer (`sizeof(char)` is 1 since plain
  `char` is in the slice: HW `plain_char.c`);
  HW `sizeof.c`; R `sizeof_*`, `alignof_op`;
- `MemberExpr`: `.`, and `->` only on a pointer parameter; `InitListExpr`: arrays and
  structs, omitted members zero (`array_filler`); `ImplicitValueInitExpr`: zero;
- `VarDecl`: block-scope `static const` objects with the rules of file-scope
  ones below (`block_static_consts`: global values of the translation, by
  declaration; any other `static` or `extern` local rejected; HW
  `static_const_locals.c`, R `static_local*.c`, `extern_local.c`);
  parameters by value `const T x` as `T x` (`const` dropped: clang rejects
  every write; `volatile` rejected; HW `const_value_params.c`, R
  `const_value_param_*.c`, `volatile_value_param.c`);
  block-scope locals without storage class (`const` allowed; `register`
  on an integer or `_Bool` local or parameter, or a pointer parameter,
  ignored: `register_ok`, HW `register_storage.c`,
  `register_pointer_params.c`, R `register_*.c`, `auto_local.c`), with
  an initializer that does not mention the variable, or scalars without
  one (`.declUninit`) whose every read follows an assignment on every path
  (`check_assigned`, README "Uninitialised locals"; `&x` passed to an
  out-parameter is a read (the copy-in) unless the callee writes `*p` before
  reading it on every path to a return (`pointee_written`; then the call
  assigns `x` and a zero is copied in; else the rejection names the call;
  HW `uninit_out_args.c`, R `uninit_out_*.c`); a struct without one
  tracked per scalar member, each written before any read of it, then
  started at zero; an array or a struct with an array member without one
  rejected; HW `uninit_locals.c`, `uninit_structs.c`, R `uninit_*.c`); at file scope only
  `static const` objects (integer, `_Bool`, struct or array of these) with a
  constant initializer (literals, integer casts, unary `+ - ~`, binary
  `+ - * / % << >> & | ^`; an operation undefined at run time is rejected,
  never folded), each read as its value (`def gv<i> : Val`; clang rejects
  every write); mutable file-scope objects (`static` or external linkage,
  integer, `_Bool`, struct or array of these, also multidimensional,
  written by nested index: HW `global_matrix.c`, R `global_matrix_*.c`; a constant initializer or
  zero) threaded as state: extra parameters of the functions that use them,
  copied out of those that write them (README "Mutable globals"); `extern`,
  thread-local, qualified, redeclared globals and `&g` rejected, as is a
  call writing `g` beside another mention of `g` in its statement or in a
  condition or conditional operand; HW `globals.c`, `global_var.c`,
  `static_global.c`; R `global_*`; `errno`, glibc's `(*__errno_location
  ())` expanded from the program's `errno`, a mutable `int` global zero at
  startup (`errno_refs`, README "errno"; any other use of
  `__errno_location` rejected; HW `errno_state.c`, R `errno_*.c`); `RecordDecl`: named complete structs;
  unions (`tagUsed` `union`, named or anonymous in a typedef, or anonymous
  in a block's declaration with its variables, `block_anon_unions`; any
  other `RecordDecl` in a block rejected) with members
  of integer types, integer arrays and structs of integer fields at the
  target's layout, padding allowed (an anonymous struct `RecordDecl` inside
  the union typing one named member); a union value is its bytes, every
  member access `c::uget` / `c::uset` at its offset, little endian; a struct
  member of a named type used as a whole too (read field by field, stored
  field by field, its padding never written: `c::uclear`); README "Unions";
  unions as locals, parameters and results of internal functions only; R
  `union_*`, HW `unions.c`, `union_decl.c`, `union_struct_whole.c`; `FieldDecl` bit-fields only of
  `signed int` (spelled `signed`) and `unsigned int`, width 1..32 (its
  `ConstantExpr` read as clang evaluated it), every store (assignment,
  compound assignment, `++`/`--`, initializer, constant initializer) wrapped
  to the width: unsigned modulo 2^w (C17 6.3.1.3p2), signed in two's
  complement (implementation-defined, 6.3.1.3p3: the pinned clang
  truncates); reads at the type clang's AST gives (a narrow unsigned field
  promotes to `int`, so `unsigned : 31` arithmetic can overflow); a plain
  `int` bit-field (signedness implementation-defined, 6.7.2p5), other types
  and unnamed bit-fields rejected; `&` of a bit-field does not compile; a
  function whose parameters hold a bit-field is not a case function; HW
  `bitfields.c`; R `bitfield`, `bitfield_plain_typedef`, `bitfield_long`,
  `bitfield_bool`, `bitfield_char`, `bitfield_unnamed`, `bitfield_out_arg`;
  `FunctionDecl`: prototyped, no variadics, defined; `inline` only on a
  function with internal linkage (`static inline`, also `inline static` and a
  `static` declaration before an `inline` definition: an ordinary internal
  function, C17 6.7.4p6), an `inline` function with external linkage (an
  inline definition, 6.7.4p7) rejected; HW `static_inline.c`; R
  `inline_extern`, `inline_extern_decl`;
- `EnumDecl`, `EnumConstantDecl`, `EnumType`: enumerations at file scope
  (C17 6.7.2.2), named, anonymous or inside a `typedef` (also of several
  names, and through further typedef names). Each constant is an `int`
  constant: its initializer folded like a `static const` one (an operation
  undefined at run time and a literal whose type is not `int` converted to
  `int` rejected; the folded value checked against clang's), an implicit
  one the previous plus 1 (the first 0). The enum type's compatible integer
  type is implementation-defined (6.7.2.2p4): the pinned clang picks
  `unsigned int` when no constant is negative, else `int` (measured with
  `_Generic` and `(enum e)-1 > 0`; a constant outside `int` does not compile
  under `-pedantic-errors`, nor does a fixed underlying type), and the
  frontend reads the enum type as that integer type wherever a type names it
  (parameters, locals, fields, results, `static const` objects, casts,
  `sizeof`), so conversions in and out are the integer rules (an out-of-range
  value is kept, never `ub`). Rejected: an enum declared in a block, a struct,
  a parameter list, a cast or a `sizeof`; an enum bit-field; a tag spelled
  like an anonymous enum's typedef name (clang prints both `enum T`); HW
  `enums.c`; R `enum_*`;
- `SwitchStmt`, `CaseStmt`, `DefaultStmt` (C17 6.8.4.2): the labels only
  directly on the body's top-level statements (a chain of labels on one
  statement admitted); the controlling value (clang's AST carries its
  promotion) is evaluated once into a fresh local, the entry index is the
  first item whose case constant equals it (each constant folded by
  `const_int`, checked against clang's value and converted to the promoted
  controlling type modulo 2^N, 6.8.4.2p5), else `default:`'s, else none;
  a loop that runs once executes every item from the entry on (fallthrough)
  and `break` leaves it; a `continue` in the body sets a flag, breaks, and
  continues the enclosing loop after the switch. Rejected: a label inside a
  nested statement (a jump into a block, Duff's device), a declaration at
  the body's top level before a label (jumped over), a switch on an enum
  covering every constant without `default` in a non-void function (clang's
  `-Wreturn-type` assumes it exhaustive, so the end could be reached
  unseen), a case constant that is a literal whose type is not `int`
  converted to a narrower signed type, or whose folding is undefined; case
  ranges, duplicate labels (also after conversion), labels before a
  declaration and non-constant labels do not compile. The definite
  assignment analysis (`check_assigned`) follows fallthrough and the
  missing `default`. HW `switch.c`; R `switch_*`;
- `GotoStmt`, `LabelStmt` (C17 6.8.6.1, 6.8.1; README "goto"): a label
  directly in a block's statement list (chains admitted), every goto to it
  inside that block (forward, backward, out of nested blocks, loops and
  switches); lowered to a segment loop per block and a pending-jump local
  (`Stmts.goto_block`), `break`/`continue` across such a block pending too.
  Rejected: a jump into a block, a label on a substatement of `if`, a loop,
  a `case` or another non-block statement, a label in a switch body's
  statement list, a forward jump past a declaration (other than a `static`
  one), computed goto (`IndirectGotoStmt`, `AddrLabelExpr`: GNU). The
  definite assignment analysis follows goto paths to a fixpoint. HW
  `goto.c`; R `goto_*`;
- `TypedefDecl`: at file scope only, naming an integer type, `_Bool` or a
  struct (possibly through another admitted typedef), or an enum type
  (above); an anonymous struct `RecordDecl` only as the type a typedef
  defines (`typedef struct { ... } T, U;`: identified by the first name, clang's
  `struct T`; a struct tag `T` too, an anonymous struct elsewhere, under
  `const`, in an array or pointer typedef, nested, or with a pointer field
  rejected; not a case function's parameter or result type; HW
  `typedef_anon_struct.c`; R `typedef_anon_struct_*`, `anon_struct_variable`); the headers' typedefs
  only `int8_t`..`int64_t`, `uint8_t`..`uint64_t`, `size_t`, `ptrdiff_t`,
  `intptr_t`, `uintptr_t`, `intmax_t`, `uintmax_t` (`long`/`unsigned long`
  on the pinned LP64 target, used as integers: HW
  `std_integer_typedefs.c`, R `typedef_wchar.c`,
  `typedef_max_align.c`), `int_leastN_t`, `uint_leastN_t`, `int_fastN_t`,
  `uint_fastN_t` for N = 8, 16, 32, 64 (glibc x86-64's choice: least-N the
  exact width, fast-8 `char`-sized, fast-16/32/64 `long`; HW
  `stdint_least_fast.c`) and the headers' `__` aliases they are declared
  through (`__int_least32_t`, `__int32_t`: clang prints a common type by the
  sugar both operands share), `__int128_t`,
  `__uint128_t` (checked against the headers' declarations); any other
  typedef name in a type is rejected; `TypedefType`: through these names
  (every declaration's desugared type is checked against clang's);
- types: the integer types `signed char`, `short`, `int`, `long`, `long long`,
  `__int128` and their unsigned forms (`Cxx.IntKind` `i8`..`u128`), plain
  `char` (`i8`: signed by the pinned `-fsigned-char`, C17 6.2.5p15; values,
  arrays, `static const` tables, fields; its literals rejected; HW
  `plain_char.c`, R `char_*.c`), `_Bool`, `struct T`, constant arrays of these (1..4096
  elements) as locals, fields and `static const` objects, multidimensional
  arrays (each dimension 1..4096, an array of arrays: nested `seq`s, each
  index checked against its own dimension) only as `static const` objects
  and the types of expressions reading them (`allow_multi`; a row decaying
  to a pointer rejected; HW `multidim_tables.c`, R `multidim*.c`), nested at most 64
  deep, at most 200 structs; `const` on locals, `static const` objects and
  the pointee of a pointer parameter only; pointers only as parameters
  (above) and as struct fields of an object pointer type that nothing uses
  (`unused_pointer_field`: the field is a placeholder `.unit` in the record,
  8 bytes in the layout; any `MemberExpr` naming it, and any initializer of
  it other than an omitted one, is a rejection, before every other pointer
  check; a struct holding one is not a case type; a pointer to a function,
  an array of pointers and a qualified pointer field are rejected; HW
  `unused_pointer_field.c`, R `ptr_field_*.c`);
- `CharacterLiteral`: a character constant of one plain ASCII character or a
  simple escape (`\n \t \v \b \r \f \a \0 \\ \' \" \?`), an `int`
  (C17 6.4.4.4p10) whose raw token is checked to denote clang's value
  (`char_const`); prefixed (`L'x'`), multi-character, octal and hex escapes
  rejected; HW `ctype_c_locale.c`, `grown_char_literal*.c`, R `char_wide.c`,
  `char_multi.c`, `char_octal.c`, `char_hex.c`; string literals stay rejected;
- `<ctype.h>` `isdigit(c)`, `isspace(c)` (`ctype_refs`, README "ctype"): each
  expansion of glibc's macro (`(*__ctype_b_loc ())[(int) (c)] & _ISdigit`,
  recognised by its shape at the token `isdigit`/`isspace`) becomes the
  library entry `c::isdigit`/`c::isspace`, glibc's C-locale value (2048,
  8192 or 0); an argument neither EOF nor an unsigned char value is `ub`
  (C17 7.4p1); every other `<ctype.h>` function, and `__ctype_b_loc` used
  directly, rejected; HW `ctype_c_locale.c`, R `ctype_*.c`;
- preprocessing (before the AST): `#include` of `<stdbool.h>`, `<stdlib.h>`,
  `<limits.h>`, `<stdint.h>`, `<stddef.h>`, `<errno.h>`, `<ctype.h>` and object-like `#define`; no
  comment on a directive's line, no line splice, no control character but tab
  and newline (README, "Names");
- names (every declaration): C17 7.1.3's reserved identifiers rejected,
  `__x` and `_X` in every scope, any other leading underscore (`_x`) at file
  scope only; `_x` is admitted for block-scope variables, parameters and
  fields; HW `underscore_names.c`; R `underscore_*.c`. A field may be
  named like a library function (`exp`, `log`, `abs`: a struct's members
  have their own name space, C17 6.2.3), not like a macro of the standard
  headers other than `<tgmath.h>` (`errno`, `stdout`, `EOF`); HW
  `field_library_names.c`; R `libc_*`. (Correction to the
  commit that introduced this rule: it said no macro of the standard headers
  is spelled `_` plus a lowercase letter; glibc's `<ctype.h>` defines the
  function-like `_tolower(c)` and `_toupper(c)` outside strict ISO mode. They
  are not defined under the pinned `-std=c17` nor by the harness's headers,
  and a function-like macro does not expand a block-scope variable named so,
  so the rule stands.) In a program marked `// lhl-implementation` (part of a C
  implementation: README, "Reserved names of an implementation"), functions,
  struct and enum tags, typedefs and fields it declares may have reserved
  names, recorded in a comment of the translation, unless the name is a
  keyword or builtin of the pinned compiler (probed: `__is_identifier`,
  `__has_builtin`), a macro of the headers or the compiler, declared by the
  headers at file scope, (not for a field) any identifier token of the
  preprocessed headers, or (for a function) a symbol defined or referenced
  by an input of the pinned link in any oracle build (startup objects, libc,
  libgcc, sanitizer runtimes; `llvm-nm`) or by the linker; HW
  `reserved_own_names.c`, `reserved_own_runtime_names.c`; R
  `reserved_own_*.c`, `reserved_own_link_*.c`. Such a program may also define
  a struct or enum tag that a header outside the oracle's translation unit
  declares (`struct tm`), unless an identifier token of the admitted and
  harness headers or a macro is the same name; HW
  `implementation_library_tag.c`, R `impl_tag_*.c`.

Operator verdicts for C's meaning: `<<` and `<<=` are C17's, the C library
entry `c::shl` (`Lib/Std.lean`): a count outside `0..N-1`, a negative signed
left operand and a signed result outside its type are undefined (the core's
`shl` is C++20's, which defines the last two). Every operator works at the
type clang's AST gives it: promotions and the usual arithmetic conversions are
its explicit `IntegralCast`s; a shift's count may have any kind; a compound
assignment computes at clang's `computeLHSType` and converts back
(C17 6.5.16.2p3), `++`/`--` at the promoted type. `,` (C17 6.5.17): as a
statement (also a `for` header's init and step) each operand is the
statement it would be alone, or an expression evaluated and discarded, left
then right (`check_assigned` follows the same order); inside an expression
`(a, b)` is `.field (.mkRecord "$comma" [a, b]) 1` (the core evaluates a
record's fields left to right, `evalList`; a `(void)` cast on `a` is
dropped), its operands keep the expression rules (no assignment or `++`
inside), a call with out-parameters in either operand is rejected (it would
be hoisted before `a`), and the comma is one operand for `unsequenced`;
HW `comma.c`, R `comma_*.c`. Unary `-` of a constant (a literal, an
enumeration constant, `sizeof`, under parentheses) whose negation fits its
type is a constant that cannot fail, not an operation that may be undefined
for `unsequenced` (`-1 - f(x)`; `-INT_MIN` stays one); HW
`negated_constant_beside_call.c`, R `neg_*.c`.

<!-- generated: kinds.py --markdown -->
| Category | Kind | Verdict | Reason |
|---|---|---|---|
| stmt | `WhileStmt` | handled |  |
| stmt | `LabelStmt` | handled |  |
| stmt | `VAArgExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `UnaryOperator` | handled |  |
| stmt | `UnaryExprOrTypeTraitExpr` | handled |  |
| stmt | `TypeTraitExpr` | rejected | C++ construct |
| stmt | `SubstNonTypeTemplateParmPackExpr` | rejected | C++ construct |
| stmt | `SubstNonTypeTemplateParmExpr` | rejected | C++ construct |
| stmt | `StringLiteral` | rejected | string literals |
| stmt | `StmtExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `SourceLocExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `SizeOfPackExpr` | rejected | C++ construct |
| stmt | `ShuffleVectorExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `SYCLUniqueStableNameExpr` | rejected | SYCL construct |
| stmt | `RequiresExpr` | rejected | C++ construct |
| stmt | `RecoveryExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `PseudoObjectExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `PredefinedExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ParenListExpr` | rejected | C++ construct |
| stmt | `ParenExpr` | handled |  |
| stmt | `PackIndexingExpr` | rejected | C++ construct |
| stmt | `PackExpansionExpr` | rejected | C++ construct |
| stmt | `UnresolvedMemberExpr` | rejected | C++ construct |
| stmt | `UnresolvedLookupExpr` | rejected | C++ construct |
| stmt | `OpenACCAsteriskSizeExpr` | rejected | OpenACC construct |
| stmt | `OpaqueValueExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `OffsetOfExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ObjCSubscriptRefExpr` | rejected | Objective-C construct |
| stmt | `ObjCStringLiteral` | rejected | Objective-C construct |
| stmt | `ObjCSelectorExpr` | rejected | Objective-C construct |
| stmt | `ObjCProtocolExpr` | rejected | Objective-C construct |
| stmt | `ObjCPropertyRefExpr` | rejected | Objective-C construct |
| stmt | `ObjCMessageExpr` | rejected | Objective-C construct |
| stmt | `ObjCIvarRefExpr` | rejected | Objective-C construct |
| stmt | `ObjCIsaExpr` | rejected | Objective-C construct |
| stmt | `ObjCIndirectCopyRestoreExpr` | rejected | Objective-C construct |
| stmt | `ObjCEncodeExpr` | rejected | Objective-C construct |
| stmt | `ObjCDictionaryLiteral` | rejected | Objective-C construct |
| stmt | `ObjCBoxedExpr` | rejected | Objective-C construct |
| stmt | `ObjCBoolLiteralExpr` | rejected | Objective-C construct |
| stmt | `ObjCAvailabilityCheckExpr` | rejected | Objective-C construct |
| stmt | `ObjCArrayLiteral` | rejected | Objective-C construct |
| stmt | `OMPIteratorExpr` | rejected | OpenMP construct |
| stmt | `OMPArrayShapingExpr` | rejected | OpenMP construct |
| stmt | `NoInitExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `MemberExpr` | handled |  |
| stmt | `MatrixSubscriptExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `MaterializeTemporaryExpr` | rejected | C++ construct |
| stmt | `MSPropertySubscriptExpr` | rejected | Microsoft extension |
| stmt | `MSPropertyRefExpr` | rejected | Microsoft extension |
| stmt | `LambdaExpr` | rejected | C++ construct |
| stmt | `IntegerLiteral` | handled |  |
| stmt | `InitListExpr` | handled |  |
| stmt | `ImplicitValueInitExpr` | handled |  |
| stmt | `ImaginaryLiteral` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `HLSLOutArgExpr` | rejected | HLSL construct |
| stmt | `GenericSelectionExpr` | rejected | _Generic |
| stmt | `GNUNullExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `FunctionParmPackExpr` | rejected | C++ construct |
| stmt | `ExprWithCleanups` | rejected | temporary object (a call's result used as an object) |
| stmt | `ConstantExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `FloatingLiteral` | handled |  |
| stmt | `FixedPointLiteral` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ExtVectorElementExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ExpressionTraitExpr` | rejected | C++ construct |
| stmt | `EmbedExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `DesignatedInitUpdateExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `DesignatedInitExpr` | rejected | designated initializer in syntactic form |
| stmt | `DependentScopeDeclRefExpr` | rejected | C++ construct |
| stmt | `DependentCoawaitExpr` | rejected | C++ construct |
| stmt | `DeclRefExpr` | handled |  |
| stmt | `CoyieldExpr` | rejected | C++ construct |
| stmt | `CoawaitExpr` | rejected | C++ construct |
| stmt | `ConvertVectorExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ConceptSpecializationExpr` | rejected | C++ construct |
| stmt | `CompoundLiteralExpr` | rejected | compound literal |
| stmt | `ChooseExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `CharacterLiteral` | handled |  |
| stmt | `ImplicitCastExpr` | handled |  |
| stmt | `ObjCBridgedCastExpr` | rejected | Objective-C construct |
| stmt | `CXXStaticCastExpr` | rejected | C++ construct |
| stmt | `CXXReinterpretCastExpr` | rejected | C++ construct |
| stmt | `CXXDynamicCastExpr` | rejected | C++ construct |
| stmt | `CXXConstCastExpr` | rejected | C++ construct |
| stmt | `CXXAddrspaceCastExpr` | rejected | C++ construct |
| stmt | `CXXFunctionalCastExpr` | rejected | C++ construct |
| stmt | `CStyleCastExpr` | handled |  |
| stmt | `BuiltinBitCastExpr` | rejected | C++ construct |
| stmt | `CallExpr` | handled |  |
| stmt | `UserDefinedLiteral` | rejected | C++ construct |
| stmt | `CXXOperatorCallExpr` | rejected | C++ construct |
| stmt | `CXXMemberCallExpr` | rejected | C++ construct |
| stmt | `CUDAKernelCallExpr` | rejected | CUDA construct |
| stmt | `CXXUuidofExpr` | rejected | C++ construct |
| stmt | `CXXUnresolvedConstructExpr` | rejected | C++ construct |
| stmt | `CXXTypeidExpr` | rejected | C++ construct |
| stmt | `CXXThrowExpr` | rejected | C++ construct |
| stmt | `CXXThisExpr` | rejected | C++ construct |
| stmt | `CXXStdInitializerListExpr` | rejected | C++ construct |
| stmt | `CXXScalarValueInitExpr` | rejected | C++ construct |
| stmt | `CXXRewrittenBinaryOperator` | rejected | C++ construct |
| stmt | `CXXPseudoDestructorExpr` | rejected | C++ construct |
| stmt | `CXXParenListInitExpr` | rejected | C++ construct |
| stmt | `CXXNullPtrLiteralExpr` | rejected | C++ construct |
| stmt | `CXXNoexceptExpr` | rejected | C++ construct |
| stmt | `CXXNewExpr` | rejected | C++ construct |
| stmt | `CXXInheritedCtorInitExpr` | rejected | C++ construct |
| stmt | `CXXFoldExpr` | rejected | C++ construct |
| stmt | `CXXDependentScopeMemberExpr` | rejected | C++ construct |
| stmt | `CXXDeleteExpr` | rejected | C++ construct |
| stmt | `CXXDefaultInitExpr` | rejected | C++ construct |
| stmt | `CXXDefaultArgExpr` | rejected | C++ construct |
| stmt | `CXXConstructExpr` | rejected | C++ construct |
| stmt | `CXXTemporaryObjectExpr` | rejected | C++ construct |
| stmt | `CXXBoolLiteralExpr` | rejected | C++ construct |
| stmt | `CXXBindTemporaryExpr` | rejected | C++ construct |
| stmt | `BlockExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `BinaryOperator` | handled |  |
| stmt | `CompoundAssignOperator` | handled |  |
| stmt | `AtomicExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `AsTypeExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ArrayTypeTraitExpr` | rejected | C++ construct |
| stmt | `ArraySubscriptExpr` | handled |  |
| stmt | `ArraySectionExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ArrayInitLoopExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ArrayInitIndexExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `AddrLabelExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ConditionalOperator` | handled |  |
| stmt | `BinaryConditionalOperator` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `AttributedStmt` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `SwitchStmt` | handled |  |
| stmt | `DefaultStmt` | handled |  |
| stmt | `CaseStmt` | handled |  |
| stmt | `SYCLKernelCallStmt` | rejected | SYCL construct |
| stmt | `SEHTryStmt` | rejected | Microsoft extension |
| stmt | `SEHLeaveStmt` | rejected | Microsoft extension |
| stmt | `SEHFinallyStmt` | rejected | Microsoft extension |
| stmt | `SEHExceptStmt` | rejected | Microsoft extension |
| stmt | `ReturnStmt` | handled |  |
| stmt | `OpenACCWaitConstruct` | rejected | OpenACC construct |
| stmt | `OpenACCUpdateConstruct` | rejected | OpenACC construct |
| stmt | `OpenACCShutdownConstruct` | rejected | OpenACC construct |
| stmt | `OpenACCSetConstruct` | rejected | OpenACC construct |
| stmt | `OpenACCInitConstruct` | rejected | OpenACC construct |
| stmt | `OpenACCExitDataConstruct` | rejected | OpenACC construct |
| stmt | `OpenACCEnterDataConstruct` | rejected | OpenACC construct |
| stmt | `OpenACCCacheConstruct` | rejected | OpenACC construct |
| stmt | `OpenACCLoopConstruct` | rejected | OpenACC construct |
| stmt | `OpenACCHostDataConstruct` | rejected | OpenACC construct |
| stmt | `OpenACCDataConstruct` | rejected | OpenACC construct |
| stmt | `OpenACCComputeConstruct` | rejected | OpenACC construct |
| stmt | `OpenACCCombinedConstruct` | rejected | OpenACC construct |
| stmt | `OpenACCAtomicConstruct` | rejected | OpenACC construct |
| stmt | `ObjCForCollectionStmt` | rejected | Objective-C construct |
| stmt | `ObjCAutoreleasePoolStmt` | rejected | Objective-C construct |
| stmt | `ObjCAtTryStmt` | rejected | Objective-C construct |
| stmt | `ObjCAtThrowStmt` | rejected | Objective-C construct |
| stmt | `ObjCAtSynchronizedStmt` | rejected | Objective-C construct |
| stmt | `ObjCAtFinallyStmt` | rejected | Objective-C construct |
| stmt | `ObjCAtCatchStmt` | rejected | Objective-C construct |
| stmt | `OMPTeamsDirective` | rejected | OpenMP construct |
| stmt | `OMPTaskyieldDirective` | rejected | OpenMP construct |
| stmt | `OMPTaskwaitDirective` | rejected | OpenMP construct |
| stmt | `OMPTaskgroupDirective` | rejected | OpenMP construct |
| stmt | `OMPTaskDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetUpdateDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetTeamsDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetParallelForDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetParallelDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetExitDataDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetEnterDataDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetDataDirective` | rejected | OpenMP construct |
| stmt | `OMPSingleDirective` | rejected | OpenMP construct |
| stmt | `OMPSectionsDirective` | rejected | OpenMP construct |
| stmt | `OMPSectionDirective` | rejected | OpenMP construct |
| stmt | `OMPScopeDirective` | rejected | OpenMP construct |
| stmt | `OMPScanDirective` | rejected | OpenMP construct |
| stmt | `OMPParallelSectionsDirective` | rejected | OpenMP construct |
| stmt | `OMPParallelMasterDirective` | rejected | OpenMP construct |
| stmt | `OMPParallelMaskedDirective` | rejected | OpenMP construct |
| stmt | `OMPParallelDirective` | rejected | OpenMP construct |
| stmt | `OMPOrderedDirective` | rejected | OpenMP construct |
| stmt | `OMPMetaDirective` | rejected | OpenMP construct |
| stmt | `OMPMasterDirective` | rejected | OpenMP construct |
| stmt | `OMPMaskedDirective` | rejected | OpenMP construct |
| stmt | `OMPUnrollDirective` | rejected | OpenMP construct |
| stmt | `OMPTileDirective` | rejected | OpenMP construct |
| stmt | `OMPStripeDirective` | rejected | OpenMP construct |
| stmt | `OMPReverseDirective` | rejected | OpenMP construct |
| stmt | `OMPInterchangeDirective` | rejected | OpenMP construct |
| stmt | `OMPTeamsGenericLoopDirective` | rejected | OpenMP construct |
| stmt | `OMPTeamsDistributeSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPTeamsDistributeParallelForSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPTeamsDistributeParallelForDirective` | rejected | OpenMP construct |
| stmt | `OMPTeamsDistributeDirective` | rejected | OpenMP construct |
| stmt | `OMPTaskLoopSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPTaskLoopDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetTeamsGenericLoopDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetTeamsDistributeSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetTeamsDistributeParallelForSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetTeamsDistributeParallelForDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetTeamsDistributeDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetParallelGenericLoopDirective` | rejected | OpenMP construct |
| stmt | `OMPTargetParallelForSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPParallelMasterTaskLoopSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPParallelMasterTaskLoopDirective` | rejected | OpenMP construct |
| stmt | `OMPParallelMaskedTaskLoopSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPParallelMaskedTaskLoopDirective` | rejected | OpenMP construct |
| stmt | `OMPParallelGenericLoopDirective` | rejected | OpenMP construct |
| stmt | `OMPParallelForSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPParallelForDirective` | rejected | OpenMP construct |
| stmt | `OMPMasterTaskLoopSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPMasterTaskLoopDirective` | rejected | OpenMP construct |
| stmt | `OMPMaskedTaskLoopSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPMaskedTaskLoopDirective` | rejected | OpenMP construct |
| stmt | `OMPGenericLoopDirective` | rejected | OpenMP construct |
| stmt | `OMPForSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPForDirective` | rejected | OpenMP construct |
| stmt | `OMPDistributeSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPDistributeParallelForSimdDirective` | rejected | OpenMP construct |
| stmt | `OMPDistributeParallelForDirective` | rejected | OpenMP construct |
| stmt | `OMPDistributeDirective` | rejected | OpenMP construct |
| stmt | `OMPInteropDirective` | rejected | OpenMP construct |
| stmt | `OMPFlushDirective` | rejected | OpenMP construct |
| stmt | `OMPErrorDirective` | rejected | OpenMP construct |
| stmt | `OMPDispatchDirective` | rejected | OpenMP construct |
| stmt | `OMPDepobjDirective` | rejected | OpenMP construct |
| stmt | `OMPCriticalDirective` | rejected | OpenMP construct |
| stmt | `OMPCancellationPointDirective` | rejected | OpenMP construct |
| stmt | `OMPCancelDirective` | rejected | OpenMP construct |
| stmt | `OMPBarrierDirective` | rejected | OpenMP construct |
| stmt | `OMPAtomicDirective` | rejected | OpenMP construct |
| stmt | `OMPAssumeDirective` | rejected | OpenMP construct |
| stmt | `OMPCanonicalLoop` | rejected | OpenMP construct |
| stmt | `NullStmt` | handled |  |
| stmt | `MSDependentExistsStmt` | rejected | Microsoft extension |
| stmt | `IndirectGotoStmt` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `IfStmt` | handled |  |
| stmt | `GotoStmt` | handled |  |
| stmt | `ForStmt` | handled |  |
| stmt | `DoStmt` | handled |  |
| stmt | `DeclStmt` | handled |  |
| stmt | `CoroutineBodyStmt` | rejected | C++ construct |
| stmt | `CoreturnStmt` | rejected | C++ construct |
| stmt | `ContinueStmt` | handled |  |
| stmt | `CompoundStmt` | handled |  |
| stmt | `CapturedStmt` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `CXXTryStmt` | rejected | C++ construct |
| stmt | `CXXForRangeStmt` | rejected | C++ construct |
| stmt | `CXXCatchStmt` | rejected | C++ construct |
| stmt | `BreakStmt` | handled |  |
| stmt | `MSAsmStmt` | rejected | Microsoft extension |
| stmt | `GCCAsmStmt` | rejected | GNU, Clang or compiler-internal extension |
| decl | `TranslationUnitDecl` | handled |  |
| decl | `TopLevelStmtDecl` | rejected | C++ construct |
| decl | `RequiresExprBodyDecl` | rejected | C++ construct |
| decl | `OutlinedFunctionDecl` | rejected | C++ construct |
| decl | `LinkageSpecDecl` | rejected | C++ construct |
| decl | `ExternCContextDecl` | rejected | C++ construct |
| decl | `ExportDecl` | rejected | C++ construct |
| decl | `CapturedDecl` | rejected | GNU, Clang or compiler-internal extension |
| decl | `BlockDecl` | rejected | GNU, Clang or compiler-internal extension |
| decl | `StaticAssertDecl` | rejected | _Static_assert |
| decl | `PragmaDetectMismatchDecl` | rejected | GNU, Clang or compiler-internal extension |
| decl | `PragmaCommentDecl` | rejected | GNU, Clang or compiler-internal extension |
| decl | `OpenACCRoutineDecl` | rejected | OpenACC construct |
| decl | `OpenACCDeclareDecl` | rejected | OpenACC construct |
| decl | `ObjCPropertyImplDecl` | rejected | Objective-C construct |
| decl | `OMPThreadPrivateDecl` | rejected | OpenMP construct |
| decl | `OMPRequiresDecl` | rejected | OpenMP construct |
| decl | `OMPAllocateDecl` | rejected | OpenMP construct |
| decl | `ObjCMethodDecl` | rejected | Objective-C construct |
| decl | `ObjCProtocolDecl` | rejected | Objective-C construct |
| decl | `ObjCInterfaceDecl` | rejected | Objective-C construct |
| decl | `ObjCImplementationDecl` | rejected | Objective-C construct |
| decl | `ObjCCategoryImplDecl` | rejected | Objective-C construct |
| decl | `ObjCCategoryDecl` | rejected | Objective-C construct |
| decl | `NamespaceDecl` | rejected | C++ construct |
| decl | `HLSLBufferDecl` | rejected | HLSL construct |
| decl | `OMPDeclareReductionDecl` | rejected | OpenMP construct |
| decl | `OMPDeclareMapperDecl` | rejected | OpenMP construct |
| decl | `UnresolvedUsingValueDecl` | rejected | C++ construct |
| decl | `UnnamedGlobalConstantDecl` | rejected | C++ construct |
| decl | `TemplateParamObjectDecl` | rejected | C++ construct |
| decl | `MSGuidDecl` | rejected | C++ construct |
| decl | `IndirectFieldDecl` | rejected | GNU, Clang or compiler-internal extension |
| decl | `EnumConstantDecl` | handled |  |
| decl | `FunctionDecl` | handled |  |
| decl | `CXXMethodDecl` | rejected | C++ construct |
| decl | `CXXDestructorDecl` | rejected | C++ construct |
| decl | `CXXConversionDecl` | rejected | C++ construct |
| decl | `CXXConstructorDecl` | rejected | C++ construct |
| decl | `CXXDeductionGuideDecl` | rejected | C++ construct |
| decl | `VarDecl` | handled |  |
| decl | `VarTemplateSpecializationDecl` | rejected | C++ construct |
| decl | `VarTemplatePartialSpecializationDecl` | rejected | C++ construct |
| decl | `ParmVarDecl` | handled |  |
| decl | `OMPCapturedExprDecl` | rejected | OpenMP construct |
| decl | `ImplicitParamDecl` | rejected | GNU, Clang or compiler-internal extension |
| decl | `DecompositionDecl` | rejected | C++ construct |
| decl | `NonTypeTemplateParmDecl` | rejected | C++ construct |
| decl | `MSPropertyDecl` | rejected | C++ construct |
| decl | `FieldDecl` | handled |  |
| decl | `ObjCIvarDecl` | rejected | Objective-C construct |
| decl | `ObjCAtDefsFieldDecl` | rejected | Objective-C construct |
| decl | `BindingDecl` | rejected | C++ construct |
| decl | `UsingShadowDecl` | rejected | C++ construct |
| decl | `ConstructorUsingShadowDecl` | rejected | C++ construct |
| decl | `UsingPackDecl` | rejected | C++ construct |
| decl | `UsingDirectiveDecl` | rejected | C++ construct |
| decl | `UnresolvedUsingIfExistsDecl` | rejected | C++ construct |
| decl | `RecordDecl` | handled |  |
| decl | `CXXRecordDecl` | rejected | C++ construct |
| decl | `ClassTemplateSpecializationDecl` | rejected | C++ construct |
| decl | `ClassTemplatePartialSpecializationDecl` | rejected | C++ construct |
| decl | `EnumDecl` | handled |  |
| decl | `UnresolvedUsingTypenameDecl` | rejected | C++ construct |
| decl | `TypedefDecl` | handled |  |
| decl | `TypeAliasDecl` | rejected | C++ construct |
| decl | `ObjCTypeParamDecl` | rejected | Objective-C construct |
| decl | `TemplateTypeParmDecl` | rejected | C++ construct |
| decl | `TemplateTemplateParmDecl` | rejected | C++ construct |
| decl | `VarTemplateDecl` | rejected | C++ construct |
| decl | `TypeAliasTemplateDecl` | rejected | C++ construct |
| decl | `FunctionTemplateDecl` | rejected | C++ construct |
| decl | `ClassTemplateDecl` | rejected | C++ construct |
| decl | `ConceptDecl` | rejected | C++ construct |
| decl | `BuiltinTemplateDecl` | rejected | C++ construct |
| decl | `ObjCPropertyDecl` | rejected | Objective-C construct |
| decl | `ObjCCompatibleAliasDecl` | rejected | Objective-C construct |
| decl | `NamespaceAliasDecl` | rejected | C++ construct |
| decl | `LabelDecl` | rejected | C++ construct |
| decl | `HLSLRootSignatureDecl` | rejected | HLSL construct |
| decl | `UsingEnumDecl` | rejected | C++ construct |
| decl | `UsingDecl` | rejected | C++ construct |
| decl | `LifetimeExtendedTemporaryDecl` | rejected | C++ construct |
| decl | `ImportDecl` | rejected | C++ construct |
| decl | `ImplicitConceptSpecializationDecl` | rejected | C++ construct |
| decl | `FriendTemplateDecl` | rejected | C++ construct |
| decl | `FriendDecl` | rejected | C++ construct |
| decl | `FileScopeAsmDecl` | rejected | GNU, Clang or compiler-internal extension |
| decl | `EmptyDecl` | rejected | empty declaration |
| decl | `AccessSpecDecl` | rejected | C++ construct |
| type | `AdjustedType` | rejected | pointer type |
| type | `DecayedType` | rejected | pointer type |
| type | `ConstantArrayType` | handled |  |
| type | `ArrayParameterType` | rejected | pointer type |
| type | `DependentSizedArrayType` | rejected | array without a constant length |
| type | `IncompleteArrayType` | rejected | array without a constant length |
| type | `VariableArrayType` | rejected | array without a constant length |
| type | `AtomicType` | rejected | GNU, Clang or C extension type |
| type | `AttributedType` | rejected | GNU, Clang or C extension type |
| type | `BTFTagAttributedType` | rejected | GNU, Clang or C extension type |
| type | `BitIntType` | rejected | GNU, Clang or C extension type |
| type | `BlockPointerType` | rejected | pointer type |
| type | `CountAttributedType` | rejected | GNU, Clang or C extension type |
| type | `BuiltinType` | handled |  |
| type | `ComplexType` | rejected | GNU, Clang or C extension type |
| type | `DecltypeType` | rejected | C++ construct |
| type | `AutoType` | rejected | C++ construct |
| type | `DeducedTemplateSpecializationType` | rejected | C++ construct |
| type | `DependentAddressSpaceType` | rejected | C++ construct |
| type | `DependentBitIntType` | rejected | C++ construct |
| type | `DependentNameType` | rejected | C++ construct |
| type | `DependentSizedExtVectorType` | rejected | C++ construct |
| type | `DependentTemplateSpecializationType` | rejected | C++ construct |
| type | `DependentVectorType` | rejected | C++ construct |
| type | `ElaboratedType` | handled |  |
| type | `FunctionNoProtoType` | rejected | function without a prototype |
| type | `FunctionProtoType` | handled |  |
| type | `HLSLAttributedResourceType` | rejected | HLSL construct |
| type | `HLSLInlineSpirvType` | rejected | HLSL construct |
| type | `InjectedClassNameType` | rejected | C++ construct |
| type | `MacroQualifiedType` | rejected | GNU, Clang or C extension type |
| type | `ConstantMatrixType` | rejected | GNU, Clang or C extension type |
| type | `DependentSizedMatrixType` | rejected | C++ construct |
| type | `MemberPointerType` | rejected | C++ construct |
| type | `ObjCObjectPointerType` | rejected | pointer type |
| type | `ObjCObjectType` | rejected | Objective-C construct |
| type | `ObjCInterfaceType` | rejected | Objective-C construct |
| type | `ObjCTypeParamType` | rejected | Objective-C construct |
| type | `PackExpansionType` | rejected | C++ construct |
| type | `PackIndexingType` | rejected | C++ construct |
| type | `ParenType` | rejected | GNU, Clang or C extension type |
| type | `PipeType` | rejected | GNU, Clang or C extension type |
| type | `PointerType` | handled |  |
| type | `LValueReferenceType` | rejected | C++ construct |
| type | `RValueReferenceType` | rejected | C++ construct |
| type | `SubstTemplateTypeParmPackType` | rejected | C++ construct |
| type | `SubstTemplateTypeParmType` | rejected | C++ construct |
| type | `EnumType` | handled |  |
| type | `RecordType` | handled |  |
| type | `TemplateSpecializationType` | rejected | C++ construct |
| type | `TemplateTypeParmType` | rejected | C++ construct |
| type | `TypeOfExprType` | rejected | GNU, Clang or C extension type |
| type | `TypeOfType` | rejected | GNU, Clang or C extension type |
| type | `TypedefType` | handled |  |
| type | `UnaryTransformType` | rejected | C++ construct |
| type | `UnresolvedUsingType` | rejected | C++ construct |
| type | `UsingType` | rejected | C++ construct |
| type | `VectorType` | rejected | GNU, Clang or C extension type |
| type | `ExtVectorType` | rejected | GNU, Clang or C extension type |
| comment | `VerbatimBlockLineComment` | ignored | comment (no meaning) |
| comment | `TextComment` | ignored | comment (no meaning) |
| comment | `InlineCommandComment` | ignored | comment (no meaning) |
| comment | `HTMLStartTagComment` | ignored | comment (no meaning) |
| comment | `HTMLEndTagComment` | ignored | comment (no meaning) |
| comment | `FullComment` | ignored | comment (no meaning) |
| comment | `ParagraphComment` | ignored | comment (no meaning) |
| comment | `BlockCommandComment` | ignored | comment (no meaning) |
| comment | `VerbatimLineComment` | ignored | comment (no meaning) |
| comment | `VerbatimBlockComment` | ignored | comment (no meaning) |
| comment | `TParamCommandComment` | ignored | comment (no meaning) |
| comment | `ParamCommandComment` | ignored | comment (no meaning) |
| cast | `Dependent` | rejected | C++ or vector conversion |
| cast | `BitCast` | rejected | pointer conversion |
| cast | `LValueBitCast` | rejected | pointer conversion |
| cast | `LValueToRValueBitCast` | rejected | pointer conversion |
| cast | `LValueToRValue` | handled |  |
| cast | `NoOp` | handled |  |
| cast | `BaseToDerived` | rejected | pointer conversion |
| cast | `DerivedToBase` | rejected | pointer conversion |
| cast | `UncheckedDerivedToBase` | rejected | pointer conversion |
| cast | `Dynamic` | rejected | pointer conversion |
| cast | `ToUnion` | rejected | pointer conversion |
| cast | `ArrayToPointerDecay` | handled |  |
| cast | `FunctionToPointerDecay` | handled |  |
| cast | `NullToPointer` | rejected | pointer conversion |
| cast | `NullToMemberPointer` | rejected | pointer conversion |
| cast | `BaseToDerivedMemberPointer` | rejected | pointer conversion |
| cast | `DerivedToBaseMemberPointer` | rejected | pointer conversion |
| cast | `MemberPointerToBoolean` | rejected | pointer conversion |
| cast | `ReinterpretMemberPointer` | rejected | pointer conversion |
| cast | `UserDefinedConversion` | rejected | C++ or vector conversion |
| cast | `ConstructorConversion` | rejected | C++ or vector conversion |
| cast | `IntegralToPointer` | rejected | pointer conversion |
| cast | `PointerToIntegral` | rejected | pointer conversion |
| cast | `PointerToBoolean` | rejected | pointer conversion |
| cast | `ToVoid` | handled |  |
| cast | `MatrixCast` | rejected | HLSL or vector conversion |
| cast | `VectorSplat` | rejected | HLSL or vector conversion |
| cast | `IntegralCast` | handled |  |
| cast | `IntegralToBoolean` | handled |  |
| cast | `IntegralToFloating` | handled |  |
| cast | `FloatingToFixedPoint` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FixedPointToFloating` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FixedPointCast` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FixedPointToIntegral` | rejected | floating-point, fixed-point or complex conversion |
| cast | `IntegralToFixedPoint` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FixedPointToBoolean` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FloatingToIntegral` | handled |  |
| cast | `FloatingToBoolean` | rejected | floating-point, fixed-point or complex conversion |
| cast | `BooleanToSignedIntegral` | rejected | C++ or vector conversion |
| cast | `FloatingCast` | rejected | floating-point, fixed-point or complex conversion |
| cast | `CPointerToObjCPointerCast` | rejected | pointer conversion |
| cast | `BlockPointerToObjCPointerCast` | rejected | pointer conversion |
| cast | `AnyPointerToBlockPointerCast` | rejected | pointer conversion |
| cast | `ObjCObjectLValueCast` | rejected | Objective-C construct |
| cast | `FloatingRealToComplex` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FloatingComplexToReal` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FloatingComplexToBoolean` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FloatingComplexCast` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FloatingComplexToIntegralComplex` | rejected | floating-point, fixed-point or complex conversion |
| cast | `IntegralRealToComplex` | rejected | floating-point, fixed-point or complex conversion |
| cast | `IntegralComplexToReal` | rejected | floating-point, fixed-point or complex conversion |
| cast | `IntegralComplexToBoolean` | rejected | floating-point, fixed-point or complex conversion |
| cast | `IntegralComplexCast` | rejected | floating-point, fixed-point or complex conversion |
| cast | `IntegralComplexToFloatingComplex` | rejected | floating-point, fixed-point or complex conversion |
| cast | `ARCProduceObject` | rejected | Objective-C construct |
| cast | `ARCConsumeObject` | rejected | Objective-C construct |
| cast | `ARCReclaimReturnedObject` | rejected | Objective-C construct |
| cast | `ARCExtendBlockObject` | rejected | Objective-C construct |
| cast | `AtomicToNonAtomic` | rejected | atomic conversion |
| cast | `NonAtomicToAtomic` | rejected | atomic conversion |
| cast | `CopyAndAutoreleaseBlockObject` | rejected | Objective-C construct |
| cast | `BuiltinFnToFnPtr` | handled |  |
| cast | `ZeroToOCLOpaqueType` | rejected | pointer conversion |
| cast | `AddressSpaceConversion` | rejected | pointer conversion |
| cast | `IntToOCLSampler` | rejected | pointer conversion |
| cast | `HLSLVectorTruncation` | rejected | HLSL or vector conversion |
| cast | `HLSLArrayRValue` | rejected | HLSL or vector conversion |
| cast | `HLSLElementwiseCast` | rejected | HLSL or vector conversion |
| cast | `HLSLAggregateSplatCast` | rejected | HLSL or vector conversion |
| binop | `PtrMemD (.*)` | rejected | C++ construct |
| binop | `PtrMemI (->*)` | rejected | C++ construct |
| binop | `Mul (*)` | handled |  |
| binop | `Div (/)` | handled |  |
| binop | `Rem (%)` | handled |  |
| binop | `Add (+)` | handled |  |
| binop | `Sub (-)` | handled |  |
| binop | `Shl (<<)` | handled |  |
| binop | `Shr (>>)` | handled |  |
| binop | `Cmp (<=>)` | rejected | C++ construct |
| binop | `LT (<)` | handled |  |
| binop | `GT (>)` | handled |  |
| binop | `LE (<=)` | handled |  |
| binop | `GE (>=)` | handled |  |
| binop | `EQ (==)` | handled |  |
| binop | `NE (!=)` | handled |  |
| binop | `And (&)` | handled |  |
| binop | `Xor (^)` | handled |  |
| binop | `Or (|)` | handled |  |
| binop | `LAnd (&&)` | handled |  |
| binop | `LOr (||)` | handled |  |
| binop | `Assign (=)` | handled |  |
| binop | `MulAssign (*=)` | handled |  |
| binop | `DivAssign (/=)` | handled |  |
| binop | `RemAssign (%=)` | handled |  |
| binop | `AddAssign (+=)` | handled |  |
| binop | `SubAssign (-=)` | handled |  |
| binop | `ShlAssign (<<=)` | handled |  |
| binop | `ShrAssign (>>=)` | handled |  |
| binop | `AndAssign (&=)` | handled |  |
| binop | `XorAssign (^=)` | handled |  |
| binop | `OrAssign (|=)` | handled |  |
| binop | `Comma (,)` | handled |  |
| unop | `PostInc (++)` | handled |  |
| unop | `PostDec (--)` | handled |  |
| unop | `PreInc (++)` | handled |  |
| unop | `PreDec (--)` | handled |  |
| unop | `AddrOf (&)` | handled |  |
| unop | `Deref (*)` | handled |  |
| unop | `Plus (+)` | handled |  |
| unop | `Minus (-)` | handled |  |
| unop | `Not (~)` | handled |  |
| unop | `LNot (!)` | handled |  |
| unop | `Real (__real)` | rejected | GNU, Clang or C extension type |
| unop | `Imag (__imag)` | rejected | GNU, Clang or C extension type |
| unop | `Extension (__extension__)` | rejected | GNU, Clang or compiler-internal extension |
| unop | `Coawait (co_await)` | rejected | C++ construct |
| attr | all 443 attributes of `Basic/AttrList.inc` | rejected | attribute |
<!-- end generated -->
