# What `java2lhl` accepts

The frontend policy (`AGENTS.md`, policy 1, "Fail-closed"): every construct is
either **rejected** with a reason or **modelled correctly**, where correct means
agreement with the pinned oracle (`../oracle.toml`) on every conformance program.
This table classifies every `com.sun.source.tree.Tree.Kind` of the pinned javac
(Temurin 25.0.4.1+1: 117 kinds, listed by `JavaDump.java --kinds`, in that
order). `Conformance/features_test.py` checks it against that list and against
`kinds.py`, and every `Conformance/reject/` program against its `expect-reject:`
reason.

Verdicts:

- **modelled**: translated; its meaning is the Lean semantics' (`../Semantics/`).
- **structural**: no semantic content of its own; checked where it occurs.
- **pattern**: admitted only in the form stated; any other form is rejected.
- **rejected**: refused, with the reason.

Beyond the kinds, the frontend checks every expression's attributed type (the
slice's types only: `int`, `long`, `boolean`, `Long`, `List<Long>`,
`ArrayList<Long>`, the file's records), every attributed method and constructor
(only those named below), and inserts every implicit conversion javac applies
(JLS 5: widening `int`→`long`, boxing `long`→`Long`, unboxing `Long`→`long`
with `NullPointerException` on `null`, binary numeric promotion, the implicit cast
of a compound assignment). Any other conversion is a rejection naming it.
Recursion and call chains deeper than 64 methods are rejected (`recursion`,
`deep_chain`): no run reaches the JVM's stack limit. Names starting with `Lhl`
(any case) and the simple names of the library types the slice or the oracle use
are reserved (`reserved_name`, `shadow_exception`). Identifiers are ASCII only: a
non-ASCII character in any name of the parse tree, as javac resolves it (Unicode
escapes decoded), is a rejection right after parsing (`non_ascii_name`,
`non_ascii_escape`, `non_ascii_local`; HW `identifiers`): the oracle passes
method names through the pinned C locale and cannot find a non-ASCII one.

Evidence: **HW** `Conformance/handwritten/<name>.java`, **R**
`Conformance/reject/<name>.java`.

| Kind | Verdict | Reason / evidence |
|---|---|---|
| `ANNOTATED_TYPE` | rejected | annotations |
| `ANNOTATION` | rejected | annotations |
| `TYPE_ANNOTATION` | rejected | annotations |
| `ARRAY_ACCESS` | rejected | arrays |
| `ARRAY_TYPE` | rejected | arrays |
| `ASSERT` | rejected | assert statements |
| `ASSIGNMENT` | pattern | to a local, as a statement. R `assign_value` |
| `BLOCK` | modelled | `Stmt.block`; static initialiser blocks rejected. HW `control` |
| `BREAK` | pattern | unlabelled only. HW `control` |
| `CASE` | rejected | switch |
| `CATCH` | rejected | try/catch |
| `CLASS` | pattern | the one top-level class (modifiers `public`/`final`, no extends/implements/type parameters); members: static methods and records. R `nested_class`, `field`, `instance_method` |
| `COMPILATION_UNIT` | pattern | no package or module; imports `java.util.List`, `java.util.ArrayList` only; one top-level class. R `import_star` |
| `CONDITIONAL_EXPRESSION` | modelled | `Expr.cond`, both branches converted to javac's attributed type of the conditional (a numeric conditional unboxes). HW `control` |
| `CONTINUE` | pattern | unlabelled only. HW `control` |
| `DO_WHILE_LOOP` | rejected | do-while loops |
| `ENHANCED_FOR_LOOP` | rejected | enhanced for loops (iterators) |
| `EXPRESSION_STATEMENT` | pattern | a call, `new`, assignment, compound assignment or ++/--. HW all |
| `MEMBER_SELECT` | pattern | only as a method-call target (`Math.min`, list methods, record accessors) or in an import |
| `MEMBER_REFERENCE` | rejected | method references (lambdas) |
| `FOR_LOOP` | pattern | initialisers, condition (absent: true), updates: `block [init, while c body step]`; `continue` runs the updates. HW `control` |
| `IDENTIFIER` | pattern | a local variable or parameter (other uses: type and package names, call targets, checked by their parent). HW all |
| `IF` | modelled | `Stmt.ite`. HW `control` |
| `IMPORT` | pattern | single-type, non-static imports of `java.util.List` and `java.util.ArrayList`. R `import_star` |
| `INSTANCE_OF` | rejected | instanceof and patterns |
| `LABELED_STATEMENT` | rejected | labels |
| `METHOD` | pattern | a static method with a body, no overloads, no type parameters or throws; the generated default constructor is ignored (never callable from the slice). R `overload`, `instance_method` |
| `METHOD_INVOCATION` | pattern | the file's static methods, `Math.min(int,int)`/`(long,long)`, `List`/`ArrayList` `size get set add(E) addAll(Collection) subList isEmpty`, record accessors; arguments converted to the parameter types. HW all; R `list_remove`, `list_of`, `record_equals` |
| `MODIFIERS` | structural | checked where they occur (class, method, record, local) |
| `NEW_ARRAY` | rejected | arrays |
| `NEW_CLASS` | pattern | `new ArrayList<>()`, `new ArrayList<>(Collection)`, a record's canonical constructor; no anonymous classes. HW `lists`, `control` |
| `LAMBDA_EXPRESSION` | rejected | lambdas |
| `PACKAGE` | rejected | packages |
| `PARENTHESIZED` | modelled | its operand. HW `integers` |
| `ANY_PATTERN` | rejected | instanceof and patterns |
| `BINDING_PATTERN` | rejected | instanceof and patterns |
| `DEFAULT_CASE_LABEL` | rejected | switch |
| `CONSTANT_CASE_LABEL` | rejected | switch |
| `PATTERN_CASE_LABEL` | rejected | switch |
| `DECONSTRUCTION_PATTERN` | rejected | instanceof and patterns |
| `PRIMITIVE_TYPE` | structural | type syntax; the attributed type is checked |
| `RETURN` | modelled | `Stmt.ret`, the value converted to the return type. HW all |
| `EMPTY_STATEMENT` | modelled | `.skip`. HW `control` |
| `SWITCH` | rejected | switch |
| `SWITCH_EXPRESSION` | rejected | switch |
| `SYNCHRONIZED` | rejected | synchronized |
| `THROW` | pattern | `throw new C()` / `throw new C("...")` for `C` in `java2lhl.EXCEPTIONS` (unchecked `java.lang` classes). HW `control`; R `throw_other_class`, `throw_cause` |
| `TRY` | rejected | try/catch |
| `PARAMETERIZED_TYPE` | structural | type syntax; the attributed type is checked |
| `UNION_TYPE` | rejected | try/catch |
| `INTERSECTION_TYPE` | rejected | generics |
| `TYPE_CAST` | pattern | only `(int)` of a `long` (narrowing, `Expr.l2i`) and identity/widening/boxing casts; reference downcasts rejected. HW `integers`; R `checked_cast` |
| `TYPE_PARAMETER` | rejected | generics |
| `VARIABLE` | pattern | a parameter, record component or local variable (modifier `final` only) of a slice type: `int`, `long`, `boolean`, `Long`, `List<Long>`, `ArrayList<Long>`, a record of the file. R `int_type`, `boolean_box`, `string_concat` |
| `WHILE_LOOP` | modelled | `Stmt.while`. HW `control`, `pager_shapes` |
| `POSTFIX_INCREMENT` | pattern | as a statement: `x = (T)(x + 1)`. HW `integers`; R `post_increment_value` |
| `POSTFIX_DECREMENT` | pattern | as `POSTFIX_INCREMENT` |
| `PREFIX_INCREMENT` | pattern | as `POSTFIX_INCREMENT` |
| `PREFIX_DECREMENT` | pattern | as `POSTFIX_INCREMENT` |
| `UNARY_PLUS` | rejected | unary + |
| `UNARY_MINUS` | modelled | wrapping negation of the promoted operand. HW `integers` |
| `BITWISE_COMPLEMENT` | rejected | bitwise operators |
| `LOGICAL_COMPLEMENT` | modelled | `Expr.not`. HW `control` |
| `MULTIPLY` | rejected | multiplication |
| `DIVIDE` | rejected | division |
| `REMAINDER` | rejected | remainder |
| `PLUS` | pattern | numeric `+` only (binary numeric promotion, wrapping); string concatenation rejected (no `String` type). HW `integers`; R `string_concat` |
| `MINUS` | modelled | wrapping `-` after promotion. HW `integers` |
| `LEFT_SHIFT` | rejected | shifts |
| `RIGHT_SHIFT` | rejected | shifts |
| `UNSIGNED_RIGHT_SHIFT` | rejected | shifts |
| `LESS_THAN` | modelled | after promotion. HW `integers` |
| `GREATER_THAN` | modelled | after promotion. HW `integers` |
| `LESS_THAN_EQUAL` | modelled | after promotion. HW `integers` |
| `GREATER_THAN_EQUAL` | modelled | after promotion. HW `integers` |
| `EQUAL_TO` | pattern | numeric (one operand primitive: promotion, unboxing), boolean, or reference identity; two `Long` boxes rejected (box cache). HW `integers`, `control`, `lists`; R `box_identity` |
| `NOT_EQUAL_TO` | pattern | as `EQUAL_TO` |
| `AND` | rejected | bitwise operators |
| `XOR` | rejected | bitwise operators |
| `OR` | rejected | bitwise operators |
| `CONDITIONAL_AND` | modelled | short-circuit. HW `control` |
| `CONDITIONAL_OR` | modelled | short-circuit. HW `control` |
| `MULTIPLY_ASSIGNMENT` | rejected | multiplication |
| `DIVIDE_ASSIGNMENT` | rejected | division |
| `REMAINDER_ASSIGNMENT` | rejected | remainder |
| `PLUS_ASSIGNMENT` | pattern | to a local, as a statement: `x = (T)(x + e)`, `x` read first. HW `integers` |
| `MINUS_ASSIGNMENT` | pattern | as `PLUS_ASSIGNMENT`. HW `integers` |
| `LEFT_SHIFT_ASSIGNMENT` | rejected | shifts |
| `RIGHT_SHIFT_ASSIGNMENT` | rejected | shifts |
| `UNSIGNED_RIGHT_SHIFT_ASSIGNMENT` | rejected | shifts |
| `AND_ASSIGNMENT` | rejected | bitwise operators |
| `XOR_ASSIGNMENT` | rejected | bitwise operators |
| `OR_ASSIGNMENT` | rejected | bitwise operators |
| `INT_LITERAL` | pattern | decimal only, range-checked on the raw text (`-2147483648` as one literal). HW `integers`; R `hex_literal`, `octal_literal` |
| `LONG_LITERAL` | pattern | decimal with `L`/`l` only, range-checked on the raw text. HW `integers`; R `underscore_literal` |
| `FLOAT_LITERAL` | rejected | floating point |
| `DOUBLE_LITERAL` | rejected | floating point |
| `BOOLEAN_LITERAL` | modelled | HW `control` |
| `CHAR_LITERAL` | rejected | char |
| `STRING_LITERAL` | pattern | only as the message of a thrown exception (not modelled). R `string_concat` |
| `NULL_LITERAL` | modelled | HW `control`, `lists` |
| `UNBOUNDED_WILDCARD` | rejected | generics |
| `EXTENDS_WILDCARD` | rejected | generics |
| `SUPER_WILDCARD` | rejected | generics |
| `ERRONEOUS` | rejected | erroneous trees (javac error) |
| `INTERFACE` | rejected | interfaces |
| `ENUM` | rejected | enums |
| `ANNOTATION_TYPE` | rejected | annotations |
| `MODULE` | rejected | modules |
| `EXPORTS` | rejected | modules |
| `OPENS` | rejected | modules |
| `PROVIDES` | rejected | modules |
| `RECORD` | pattern | a nested record whose components have slice types, empty body (canonical constructor and accessors only). HW `control`, `pager_shapes`; R `record_body`, `record_equals` |
| `REQUIRES` | rejected | modules |
| `USES` | rejected | modules |
| `OTHER` | rejected | trees outside com.sun.source (OTHER) |
| `YIELD` | rejected | switch |
