# What `js2lhl.py` accepts

The frontend policy (`AGENTS.md`, policy 1, "Fail-closed"): every JavaScript
construct is either **rejected** with a reason or **modelled correctly**, where
correct means agreement with the pinned Node (`../oracle.toml`) on every
conformance program. The first table classifies every ESTree node type of the
pinned Acorn 8.19.0 (every quoted name on a `type:` line of its `acorn.d.ts`), the
second every operator of its operator types and every `VariableDeclaration` kind.
`Conformance/features_test.py` reads `acorn.d.ts` and checks both tables against it
and against `NODES`, `OPERATORS` and `DECL_KINDS` in `js2lhl.py`, which the frontend
enforces on every node of the input (`check_kinds`), and checks every
`Conformance/reject/` program against its `expect-reject:` reason.

Before classification the program must pass `node --check` as a `.cjs` file under
the pinned Node (compile first: strict-mode early errors, duplicate parameters,
`let` redeclarations are rejections with Node's message).

Verdicts:

- **modelled**: translated; its meaning is the Lean semantics' (`../Semantics/Interp.lean`).
- **structural**: no semantic content.
- **pattern**: admitted only in the form stated; any other form is rejected.
- **rejected**: refused, with the reason.

Evidence: **HW** `Conformance/handwritten/<name>.js`, run against Node and the
interpreter case by case; **R** `Conformance/reject/<name>.js`, rejected for its
`// expect-reject:` reason.

## Names (static resolution, sound for the slice)

The file is `"use strict"` followed by function declarations only, so the module
scope holds exactly the functions, never rebound. Inside a function, a name is the
nearest enclosing parameter or `let`/`const` binding (block scoping, declared
anywhere in its block: a read before the declaration ran is a `ReferenceError`, HW
scopes). Any other name must be a called module function, `undefined`, `Math` in
`Math.min`, or `RangeError`/`TypeError`/`Error` after `throw new`. A binding or
function named like one of those, or like a name the CommonJS wrapper defines
(`module`, `exports`, `require`, `__filename`, `__dirname`), or `NaN`, `Infinity`,
`globalThis`, `arguments`, `eval`, or like any global of the pinned Node (every own
property of its `globalThis`: `Number`, `Object`, `Array`, ..., read by
`acorn_dump.cjs` at translation time), is rejected (R shadow_undefined, shadow_number); so is
assignment to a `const` (R const_assign) or to an undeclared name (R
implicit_global), and recursion (R recursion: V8's stack limit is not modelled).

## Values and limits

`undefined`, `null`, booleans, Numbers that are safe integers (`|n| ≤ 2^53 - 1`),
arrays (heap objects with identity: `===` compares references, `slice`/`concat`
copy, `push` mutates). A Number result beyond the safe integers is the outcome
`RANGE` (JavaScript gives a rounded double, which the slice does not model); the
oracle runs an instrumented copy (`Conformance/oracle/instrument.cjs`) that ends the
case with `RANGE` at the same point, so these cases are compared, not dropped
(HW numbers). The instrumentation's helper uses no binding a program can declare, and its names (`__lhl*`) are reserved. A numeric literal beyond 2^53 - 1
is rejected on its raw text (R unsafe_literal). Operators on non-Numbers (`null +
1`, `true < 2`) need coercions the slice does not model: every coercion position
must be statically a Number (`Frontend/jstypes.py`, README "Limits"), else the
program is rejected (R null_plus, undefined_minus, bool_less, negate_null,
min_bool, slice_null, index_bool, index_array, increment_null,
decrement_maybe_null, element_arith, call_null_arg, missing_num_arg,
narrowing_lost; HW typing). `push(...xs)` with more than 65 536
elements is `RESOURCE` (V8 throws `RangeError` near 125 000 at top level and fewer
deeper in the stack), dropped against a value or a `RangeError`.

## Node types

| Node type | Verdict | Reason / evidence |
|---|---|---|
| `ArrayExpression` | pattern | without holes or spread: a new array (HW arrays) |
| `ArrayPattern` | pattern | flat names only, in const/let and assignment (HW pager_shapes) |
| `ArrowFunctionExpression` | rejected | arrow functions (closures) |
| `AssignmentExpression` | pattern | `=`, `+=`, `-=` as a statement or for update on a let binding or parameter; `[a, b] = e` (R const_assign, assign_value) |
| `AssignmentPattern` | rejected | default values |
| `AwaitExpression` | rejected | async functions |
| `BinaryExpression` | pattern | the modelled operators below, on statically-Number operands (else rejected) |
| `Block` | structural | a comment |
| `BlockStatement` | modelled | block scope; its let/const are uninitialised on entry (HW scopes) |
| `BreakStatement` | pattern | without a label (HW control) |
| `CallExpression` | pattern | a module function, `Math.min(...)` (≥ 1 argument), `e.slice(...)`, `e.concat(...)`, `e.push(...)` (R unknown_method) |
| `CatchClause` | rejected | try |
| `ChainExpression` | rejected | optional chaining |
| `ClassBody` | rejected | classes |
| `ClassDeclaration` | rejected | classes |
| `ClassExpression` | rejected | classes |
| `ConditionalExpression` | modelled | HW pager_shapes |
| `ContinueStatement` | pattern | without a label; a for loop's update still runs (HW control) |
| `DebuggerStatement` | rejected | debugger |
| `DoWhileStatement` | rejected | do-while loops |
| `EmptyStatement` | modelled | no effect |
| `ExportAllDeclaration` | rejected | modules (export) |
| `ExportDefaultDeclaration` | rejected | modules (export) |
| `ExportNamedDeclaration` | rejected | modules (export) |
| `ExportSpecifier` | rejected | modules (export) |
| `ExpressionStatement` | pattern | an expression, assignment or update statement; the file's first "use strict" directive (HW all) |
| `ForInStatement` | rejected | for-in loops |
| `ForOfStatement` | rejected | for-of loops |
| `ForStatement` | pattern | init, test, update; per-iteration bindings unobservable without closures (HW control) |
| `FunctionDeclaration` | pattern | module level only, plain parameters, not async/generator, no recursion, not shadowing a reserved name (R recursion, nested_function) |
| `FunctionExpression` | rejected | function expressions (closures) |
| `Identifier` | modelled | a parameter or let/const binding, `undefined`, a called module function, `Math` in `Math.min`, an error class after `throw new` (R implicit_global, shadow_undefined) |
| `IfStatement` | modelled | HW all |
| `ImportAttribute` | rejected | modules (import) |
| `ImportDeclaration` | rejected | modules (import) |
| `ImportDefaultSpecifier` | rejected | modules (import) |
| `ImportExpression` | rejected | modules (import) |
| `ImportNamespaceSpecifier` | rejected | modules (import) |
| `ImportSpecifier` | rejected | modules (import) |
| `LabeledStatement` | rejected | labels |
| `Line` | structural | a comment |
| `Literal` | pattern | null, true, false, decimal integer literals up to 2^53-1 checked on the raw text, a string only as the error constructor's argument (R unsafe_literal, bigint_literal) |
| `LogicalExpression` | pattern | `&&`, `||` (values, not booleans: HW control) |
| `MemberExpression` | pattern | `e[i]` with `e` statically an array and `i` statically a Number (out of range: undefined; R index_scalar_key_mask, index_scalar_bool, index_maybe_array), `e.length`, and the callee of slice/concat/push (R property) |
| `MetaProperty` | rejected | new.target and import.meta |
| `MethodDefinition` | rejected | classes |
| `NewExpression` | pattern | only as `throw new C(...)` |
| `ObjectExpression` | rejected | objects |
| `ObjectPattern` | rejected | object destructuring |
| `ParenthesizedExpression` | rejected | not produced (preserveParens is off) |
| `PrivateIdentifier` | rejected | classes |
| `Program` | pattern | script with "use strict" first and only function declarations after it (HW all; R sloppy_mode, module_level_stmt) |
| `Property` | rejected | objects |
| `PropertyDefinition` | rejected | classes |
| `RestElement` | rejected | rest elements |
| `ReturnStatement` | modelled | HW all |
| `SequenceExpression` | rejected | the comma operator |
| `SpreadElement` | pattern | only in push arguments (`acc.push(...xs)`; beyond 65536 elements RESOURCE) (R spread_call) |
| `StaticBlock` | rejected | classes |
| `Super` | rejected | classes |
| `SwitchCase` | rejected | switch |
| `SwitchStatement` | rejected | switch |
| `TaggedTemplateExpression` | rejected | template literals (strings) |
| `TemplateElement` | rejected | template literals (strings) |
| `TemplateLiteral` | rejected | template literals (strings) |
| `ThisExpression` | rejected | this |
| `ThrowStatement` | pattern | `throw new RangeError|TypeError|Error()` with at most one string literal (R throw_value) |
| `TryStatement` | rejected | try |
| `UnaryExpression` | pattern | `-` and `!` only (operators below) |
| `UpdateExpression` | pattern | `x++`/`x--` as a statement or for update, on a let binding or parameter |
| `VariableDeclaration` | pattern | let and const, in a block (not as a lone if/loop body) (R var_decl) |
| `VariableDeclarator` | pattern | a name or a flat array pattern of names (HW pager_shapes) |
| `WhileStatement` | modelled | HW pager_shapes, control |
| `WithStatement` | rejected | with |
| `YieldExpression` | rejected | generators |

## Operators and declaration kinds

| Operator | Verdict | Reason |
|---|---|---|
| BinaryOperator `+` | modelled | on Numbers; safe-integer results or RANGE |
| BinaryOperator `-` | modelled | on Numbers; safe-integer results or RANGE |
| BinaryOperator `<` | modelled | on statically-Number operands (else rejected) |
| BinaryOperator `<=` | modelled | on statically-Number operands (else rejected) |
| BinaryOperator `>` | modelled | on statically-Number operands (else rejected) |
| BinaryOperator `>=` | modelled | on statically-Number operands (else rejected) |
| BinaryOperator `===` | modelled | any values; arrays by identity |
| BinaryOperator `!==` | modelled | any values; arrays by identity |
| BinaryOperator `==` | rejected | == (loose equality; use ===) |
| BinaryOperator `!=` | rejected | != (loose inequality; use !==) |
| BinaryOperator `<<` | rejected | bitwise operators (int32) |
| BinaryOperator `>>` | rejected | bitwise operators (int32) |
| BinaryOperator `>>>` | rejected | bitwise operators (uint32) |
| BinaryOperator `*` | rejected | * (non-integer Number results) |
| BinaryOperator `/` | rejected | / (division, doubles) |
| BinaryOperator `%` | rejected | % (doubles) |
| BinaryOperator `|` | rejected | bitwise operators (int32) |
| BinaryOperator `^` | rejected | bitwise operators (int32) |
| BinaryOperator `&` | rejected | bitwise operators (int32) |
| BinaryOperator `in` | rejected | in (properties) |
| BinaryOperator `instanceof` | rejected | instanceof (prototypes) |
| BinaryOperator `**` | rejected | ** (doubles) |
| UnaryOperator `-` | modelled | `-` on Numbers, `!` ToBoolean |
| UnaryOperator `!` | modelled | `-` on Numbers, `!` ToBoolean |
| UnaryOperator `+` | rejected | unary + (ToNumber) |
| UnaryOperator `~` | rejected | bitwise operators (int32) |
| UnaryOperator `typeof` | rejected | typeof (strings) |
| UnaryOperator `void` | rejected | void |
| UnaryOperator `delete` | rejected | delete (holes) |
| LogicalOperator `&&` | modelled | short-circuit |
| LogicalOperator `||` | modelled | short-circuit |
| LogicalOperator `??` | rejected | ?? (nullish coalescing) |
| AssignmentOperator `=` | pattern | statement position, on a let binding or parameter |
| AssignmentOperator `+=` | pattern | statement position, on a let binding or parameter |
| AssignmentOperator `-=` | pattern | statement position, on a let binding or parameter |
| AssignmentOperator `*=` | rejected | compound assignment outside the slice |
| AssignmentOperator `/=` | rejected | compound assignment outside the slice |
| AssignmentOperator `%=` | rejected | compound assignment outside the slice |
| AssignmentOperator `<<=` | rejected | compound assignment outside the slice |
| AssignmentOperator `>>=` | rejected | compound assignment outside the slice |
| AssignmentOperator `>>>=` | rejected | compound assignment outside the slice |
| AssignmentOperator `|=` | rejected | compound assignment outside the slice |
| AssignmentOperator `^=` | rejected | compound assignment outside the slice |
| AssignmentOperator `&=` | rejected | compound assignment outside the slice |
| AssignmentOperator `**=` | rejected | compound assignment outside the slice |
| AssignmentOperator `||=` | rejected | compound assignment outside the slice |
| AssignmentOperator `&&=` | rejected | compound assignment outside the slice |
| AssignmentOperator `??=` | rejected | compound assignment outside the slice |
| UpdateOperator `++` | pattern | statement position |
| UpdateOperator `--` | pattern | statement position |
| kind `let` | modelled | block scope, TDZ |
| kind `const` | modelled | block scope, TDZ |
| kind `var` | rejected | function scope and hoisting |
| kind `using` | rejected | explicit resource management |
| kind `await using` | rejected | explicit resource management |
