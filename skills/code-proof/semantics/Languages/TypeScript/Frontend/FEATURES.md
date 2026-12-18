# What `ts2lhl.py` accepts

The frontend policy (`AGENTS.md`, policy 1, "Fail-closed"): every TypeScript
construct is either **rejected** with a reason or **modelled correctly**, where
correct means agreement with the pinned oracle (`../oracle.toml`: tsc 7.0.2, then
the emitted JavaScript on Node 24.21.0) on every conformance program.

A program goes through three gates, each a rejection when it fails. Before them,
the resource bounds (README, "Limits"): brackets nested deeper than 64 in the
source text (R deep_array_literal) and a parse tree deeper than 200 nodes (read
through the pinned API without type checking; R deep_conditional,
deep_and_chain) are rejected before tsc checks the program, whose checking time
is superlinear in nesting; after them, more than 100 functions (R
too_many_functions).

1. **tsc** (compile first): `tsc -p tsconfig.json --noEmit` in the controlled
   project (`tsproject.py`; the `tsconfig` of `oracle.toml`: strict, target ES2022,
   CommonJS, `lib: ["es2022"]` only, `types: []`, noUncheckedIndexedAccess,
   noImplicitReturns, isolatedModules) must exit 0. Type errors, DOM globals
   (`length`, `name`: not in es2022, R dom_global), namespaces with values under
   isolatedModules (R namespace_value) are rejected here, with tsc's message.
2. **The typed tree** (`ts_dump.mjs`, the pinned `typescript/unstable/sync` API on
   the same project): the table below, by node kind; plus the checks on forms of
   accepted kinds and on types:
   - comment directives anywhere in the text (`@ts-ignore`, `@ts-expect-error`,
     `@ts-nocheck`, `@ts-check`, and `///` anywhere, as in `/// <reference
     lib="dom" />`, which tsc honours even after a block comment): they change
     what tsc checks (R ts_ignore, ts_expect_error, ts_nocheck, dom_reference,
     dom_reference_after_comment);
   - identifiers: ASCII letters, digits and `_` only, written as they read (the
     raw source text equals the name): non-ASCII, escaped (`\u0066`) and `$`
     names are rejected (R non_ascii_function, non_ascii_local,
     escaped_identifier, dollar_identifier);
   - empty tuple types `[]` anywhere (R empty_tuple_return, empty_tuple_covariant,
     empty_tuple_union_param): the pinned typed API's `getTypeAtLocation` panics
     on values of that type, so they are rejected before any type query; and any
     other failure of the typed API's server on a program is a rejection naming
     it (`the pinned TypeScript typed API failed on this program (...)`), never a
     frontend crash;
   - definite assignment `let x!: T` (R definite_assignment), function
     declarations without a body (overloads, R overload; `declare` is rejected by
     kind, R declare_function), `this` parameters (R this_param), explicit type
     arguments on calls;
   - **any**: every identifier with a value (binding names, parameter names and
     uses) and every expression node whose checker type contains `any`, at any
     depth of unions, arrays and tuples, is a rejection: explicit (`any`, R
     any_annotation, rejected by kind too), implicit (`let y;` evolving through
     assignments, R implicit_any), evolving arrays (`const a = [];`, R
     evolving_array);
   - **parameter types**: each parameter's checker type must be a union of
     `number` (and number literals), `boolean` (and `true`/`false`), `null`,
     `undefined` (an optional parameter adds it), arrays and tuples of any
     element type; anything else (`void`, `Number`, `unknown`, objects, strings) is
     a rejection naming the type (R void_param, number_object_param). These kinds
     are the function's signature (`Func.sig`): the emitted body is checked
     against it (step 3), and `Js.run` refuses a call from outside it.
3. **The emitted JavaScript**: tsc emits `out/prog.js` (noEmitOnError), the very
   program the oracle runs, and the JavaScript frontend translates it unchanged
   (`Languages/JavaScript/Frontend/FEATURES.md`: its ESTree node types, operators,
   declaration kinds, names, numeric literals on their raw text, recursion and the
   stack-weight bound, the static kind checker), its rejections prefixed
   `emitted JavaScript:`. One change: the kind checker checks each body against
   the TypeScript signature instead of inferring one from uses, and narrows
   through `&&`/`||` in a condition (`if (a === null || b === null) return;`),
   which is sound by their truth tables. TypeScript's own narrowing beyond the
   kind checker's (truthiness, `typeof`, element types) is not trusted: a coercion
   position that the kind checker cannot prove a Number is a rejection (R
   truthy_narrowing, element_arith).

Erasure is exact for the accepted kinds: a type annotation, alias, union, tuple or
optional mark (`?`) has no run-time effect, and the emitted code of every accepted
construct is the construct itself (ES2022 target: no down-levelling; enums,
namespaces, parameter properties, decorators, `using` and other emit-producing
constructs are rejected). `"use strict"` is emitted by tsc (strict mode), as the
JavaScript frontend requires.

Unsound corners of TypeScript's types, and how the slice stays sound: array
covariance (`const ys: (number | null)[] = xs` with `xs: number[]`, then
`ys.push(null)`) is modelled, because element types are never trusted (an element
read is any value of the slice; HW arrays `covariant`); `any`, `as`, `!`, `<T>e`
and `@ts-ignore` are rejected; index reads are `number | undefined`
(noUncheckedIndexedAccess) and out-of-range reads are `undefined` on both sides.

Verdicts:

- **js**: the node is emitted as JavaScript and classified there (step 3).
- **erased**: a type, removed by tsc; its kinds bound the signature (parameters).
- **structural**: no semantic content (tokens and keywords that are part of their
  parent's syntax, trivia, JSDoc).
- **rejected**: refused, with the reason.

Evidence: **HW** `Conformance/handwritten/<name>.ts`, run against the oracle and
the interpreter case by case; **R** `Conformance/reject/<name>.ts`, rejected for
its `// expect-reject:` reason. `Conformance/features_test.py` reads the pinned
`SyntaxKind` enum by program and checks the tables below against it and against
`ts2lhl.KINDS` (386 names, 352 values; a value is classified under its first name,
the other names are aliases, listed after the table).

## Every SyntaxKind of TypeScript 7.0.2

| Kind | Verdict | Reason or note |
|---|---|---|
| `Unknown` | rejected | 0: unknown syntax |
| `EndOfFile` | structural | 1: end of the file |
| `SingleLineCommentTrivia` | structural | 2: trivia (comments, whitespace): not nodes; comment directives are checked on the text |
| `MultiLineCommentTrivia` | structural | 3: trivia (comments, whitespace): not nodes; comment directives are checked on the text |
| `NewLineTrivia` | structural | 4: trivia (comments, whitespace): not nodes; comment directives are checked on the text |
| `WhitespaceTrivia` | structural | 5: trivia (comments, whitespace): not nodes; comment directives are checked on the text |
| `ConflictMarkerTrivia` | structural | 6: trivia (comments, whitespace): not nodes; comment directives are checked on the text |
| `NonTextFileMarkerTrivia` | structural | 7: trivia (comments, whitespace): not nodes; comment directives are checked on the text |
| `NumericLiteral` | js | 8: a literal: classified by js2lhl on the emitted JavaScript (numbers on their raw text) |
| `BigIntLiteral` | js | 9: a literal: classified by js2lhl on the emitted JavaScript (numbers on their raw text) |
| `StringLiteral` | js | 10: a literal: classified by js2lhl on the emitted JavaScript (numbers on their raw text) |
| `JsxText` | rejected | 11: JSX |
| `JsxTextAllWhiteSpaces` | rejected | 12: JSX |
| `RegularExpressionLiteral` | js | 13: a literal: classified by js2lhl on the emitted JavaScript (numbers on their raw text) |
| `NoSubstitutionTemplateLiteral` | js | 14: a literal: classified by js2lhl on the emitted JavaScript (numbers on their raw text) |
| `TemplateHead` | js | 15: a literal: classified by js2lhl on the emitted JavaScript (numbers on their raw text) |
| `TemplateMiddle` | js | 16: a literal: classified by js2lhl on the emitted JavaScript (numbers on their raw text) |
| `TemplateTail` | js | 17: a literal: classified by js2lhl on the emitted JavaScript (numbers on their raw text) |
| `OpenBraceToken` | structural | 18: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `CloseBraceToken` | structural | 19: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `OpenParenToken` | structural | 20: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `CloseParenToken` | structural | 21: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `OpenBracketToken` | structural | 22: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `CloseBracketToken` | structural | 23: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `DotToken` | structural | 24: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `DotDotDotToken` | structural | 25: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `SemicolonToken` | structural | 26: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `CommaToken` | structural | 27: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `QuestionDotToken` | structural | 28: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `LessThanToken` | structural | 29: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `LessThanSlashToken` | structural | 30: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `GreaterThanToken` | structural | 31: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `LessThanEqualsToken` | structural | 32: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `GreaterThanEqualsToken` | structural | 33: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `EqualsEqualsToken` | structural | 34: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `ExclamationEqualsToken` | structural | 35: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `EqualsEqualsEqualsToken` | structural | 36: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `ExclamationEqualsEqualsToken` | structural | 37: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `EqualsGreaterThanToken` | structural | 38: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `PlusToken` | structural | 39: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `MinusToken` | structural | 40: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `AsteriskToken` | structural | 41: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `AsteriskAsteriskToken` | structural | 42: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `SlashToken` | structural | 43: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `PercentToken` | structural | 44: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `PlusPlusToken` | structural | 45: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `MinusMinusToken` | structural | 46: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `LessThanLessThanToken` | structural | 47: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `GreaterThanGreaterThanToken` | structural | 48: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `GreaterThanGreaterThanGreaterThanToken` | structural | 49: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `AmpersandToken` | structural | 50: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `BarToken` | structural | 51: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `CaretToken` | structural | 52: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `ExclamationToken` | structural | 53: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `TildeToken` | structural | 54: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `AmpersandAmpersandToken` | structural | 55: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `BarBarToken` | structural | 56: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `QuestionToken` | structural | 57: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `ColonToken` | structural | 58: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `AtToken` | structural | 59: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `QuestionQuestionToken` | structural | 60: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `BacktickToken` | structural | 61: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `HashToken` | structural | 62: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `EqualsToken` | structural | 63: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `PlusEqualsToken` | structural | 64: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `MinusEqualsToken` | structural | 65: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `AsteriskEqualsToken` | structural | 66: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `AsteriskAsteriskEqualsToken` | structural | 67: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `SlashEqualsToken` | structural | 68: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `PercentEqualsToken` | structural | 69: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `LessThanLessThanEqualsToken` | structural | 70: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `GreaterThanGreaterThanEqualsToken` | structural | 71: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `GreaterThanGreaterThanGreaterThanEqualsToken` | structural | 72: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `AmpersandEqualsToken` | structural | 73: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `BarEqualsToken` | structural | 74: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `BarBarEqualsToken` | structural | 75: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `AmpersandAmpersandEqualsToken` | structural | 76: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `QuestionQuestionEqualsToken` | structural | 77: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `CaretEqualsToken` | structural | 78: punctuation and operator tokens: operators are classified by js2lhl on the emitted JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent |
| `Identifier` | js | 79: a name: resolved by js2lhl on the emitted JavaScript (type names are erased) |
| `PrivateIdentifier` | rejected | 80: classes (private names) |
| `JSDocCommentTextToken` | structural | 81: JSDoc text: a comment, no meaning in a .ts file |
| `BreakKeyword` | structural | 82: keyword or token: part of its parent's syntax, never a node of its own |
| `CaseKeyword` | structural | 83: keyword or token: part of its parent's syntax, never a node of its own |
| `CatchKeyword` | structural | 84: keyword or token: part of its parent's syntax, never a node of its own |
| `ClassKeyword` | structural | 85: keyword or token: part of its parent's syntax, never a node of its own |
| `ConstKeyword` | rejected | 86: const enums |
| `ContinueKeyword` | structural | 87: keyword or token: part of its parent's syntax, never a node of its own |
| `DebuggerKeyword` | structural | 88: keyword or token: part of its parent's syntax, never a node of its own |
| `DefaultKeyword` | rejected | 89: modules (export) |
| `DeleteKeyword` | structural | 90: keyword or token: part of its parent's syntax, never a node of its own |
| `DoKeyword` | structural | 91: keyword or token: part of its parent's syntax, never a node of its own |
| `ElseKeyword` | structural | 92: keyword or token: part of its parent's syntax, never a node of its own |
| `EnumKeyword` | structural | 93: keyword or token: part of its parent's syntax, never a node of its own |
| `ExportKeyword` | rejected | 94: modules (export) |
| `ExtendsKeyword` | structural | 95: keyword or token: part of its parent's syntax, never a node of its own |
| `FalseKeyword` | js | 96: a value keyword: classified by js2lhl on the emitted JavaScript |
| `FinallyKeyword` | structural | 97: keyword or token: part of its parent's syntax, never a node of its own |
| `ForKeyword` | structural | 98: keyword or token: part of its parent's syntax, never a node of its own |
| `FunctionKeyword` | structural | 99: keyword or token: part of its parent's syntax, never a node of its own |
| `IfKeyword` | structural | 100: keyword or token: part of its parent's syntax, never a node of its own |
| `ImportKeyword` | js | 101: a value keyword: classified by js2lhl on the emitted JavaScript |
| `InKeyword` | rejected | 102: in and out (variance annotations, the in operator) |
| `InstanceOfKeyword` | structural | 103: keyword or token: part of its parent's syntax, never a node of its own |
| `NewKeyword` | structural | 104: keyword or token: part of its parent's syntax, never a node of its own |
| `NullKeyword` | js | 105: a value keyword: classified by js2lhl on the emitted JavaScript |
| `ReturnKeyword` | structural | 106: keyword or token: part of its parent's syntax, never a node of its own |
| `SuperKeyword` | js | 107: a value keyword: classified by js2lhl on the emitted JavaScript |
| `SwitchKeyword` | structural | 108: keyword or token: part of its parent's syntax, never a node of its own |
| `ThisKeyword` | js | 109: a value keyword: classified by js2lhl on the emitted JavaScript |
| `ThrowKeyword` | structural | 110: keyword or token: part of its parent's syntax, never a node of its own |
| `TrueKeyword` | js | 111: a value keyword: classified by js2lhl on the emitted JavaScript |
| `TryKeyword` | structural | 112: keyword or token: part of its parent's syntax, never a node of its own |
| `TypeOfKeyword` | structural | 113: keyword or token: part of its parent's syntax, never a node of its own |
| `VarKeyword` | structural | 114: keyword or token: part of its parent's syntax, never a node of its own |
| `VoidKeyword` | erased | 115: a type keyword inside the slice's types, erased by tsc |
| `WhileKeyword` | structural | 116: keyword or token: part of its parent's syntax, never a node of its own |
| `WithKeyword` | structural | 117: keyword or token: part of its parent's syntax, never a node of its own |
| `ImplementsKeyword` | structural | 118: keyword or token: part of its parent's syntax, never a node of its own |
| `InterfaceKeyword` | structural | 119: keyword or token: part of its parent's syntax, never a node of its own |
| `LetKeyword` | structural | 120: keyword or token: part of its parent's syntax, never a node of its own |
| `PackageKeyword` | structural | 121: keyword or token: part of its parent's syntax, never a node of its own |
| `PrivateKeyword` | rejected | 122: classes (modifiers) |
| `ProtectedKeyword` | rejected | 123: classes (modifiers) |
| `PublicKeyword` | rejected | 124: classes (modifiers) |
| `StaticKeyword` | rejected | 125: classes (modifiers) |
| `YieldKeyword` | structural | 126: keyword or token: part of its parent's syntax, never a node of its own |
| `AbstractKeyword` | rejected | 127: classes (modifiers) |
| `AccessorKeyword` | rejected | 128: classes (modifiers) |
| `AsKeyword` | structural | 129: keyword or token: part of its parent's syntax, never a node of its own |
| `AssertsKeyword` | rejected | 130: type predicates |
| `AssertKeyword` | structural | 131: keyword or token: part of its parent's syntax, never a node of its own |
| `AnyKeyword` | rejected | 132: any |
| `AsyncKeyword` | rejected | 133: async functions |
| `AwaitKeyword` | rejected | 134: async functions |
| `BooleanKeyword` | erased | 135: a type keyword inside the slice's types, erased by tsc |
| `ConstructorKeyword` | structural | 136: keyword or token: part of its parent's syntax, never a node of its own |
| `DeclareKeyword` | rejected | 137: declare |
| `GetKeyword` | structural | 138: keyword or token: part of its parent's syntax, never a node of its own |
| `ImmediateKeyword` | structural | 139: keyword or token: part of its parent's syntax, never a node of its own |
| `InferKeyword` | structural | 140: keyword or token: part of its parent's syntax, never a node of its own |
| `IntrinsicKeyword` | rejected | 141: intrinsic types |
| `IsKeyword` | structural | 142: keyword or token: part of its parent's syntax, never a node of its own |
| `KeyOfKeyword` | structural | 143: keyword or token: part of its parent's syntax, never a node of its own |
| `ModuleKeyword` | structural | 144: keyword or token: part of its parent's syntax, never a node of its own |
| `NamespaceKeyword` | structural | 145: keyword or token: part of its parent's syntax, never a node of its own |
| `NeverKeyword` | rejected | 146: never |
| `OutKeyword` | rejected | 147: in and out (variance annotations, the in operator) |
| `ReadonlyKeyword` | rejected | 148: classes (modifiers) |
| `RequireKeyword` | structural | 149: keyword or token: part of its parent's syntax, never a node of its own |
| `NumberKeyword` | erased | 150: a type keyword inside the slice's types, erased by tsc |
| `ObjectKeyword` | rejected | 151: objects |
| `SatisfiesKeyword` | structural | 152: keyword or token: part of its parent's syntax, never a node of its own |
| `SetKeyword` | structural | 153: keyword or token: part of its parent's syntax, never a node of its own |
| `StringKeyword` | rejected | 154: strings |
| `SymbolKeyword` | rejected | 155: symbols |
| `TypeKeyword` | structural | 156: keyword or token: part of its parent's syntax, never a node of its own |
| `UndefinedKeyword` | erased | 157: a type keyword inside the slice's types, erased by tsc |
| `UniqueKeyword` | rejected | 158: symbols |
| `UnknownKeyword` | rejected | 159: unknown (needs typeof narrowing) |
| `UsingKeyword` | structural | 160: keyword or token: part of its parent's syntax, never a node of its own |
| `FromKeyword` | structural | 161: keyword or token: part of its parent's syntax, never a node of its own |
| `GlobalKeyword` | structural | 162: keyword or token: part of its parent's syntax, never a node of its own |
| `BigIntKeyword` | rejected | 163: BigInt |
| `OverrideKeyword` | rejected | 164: classes (modifiers) |
| `OfKeyword` | structural | 165: keyword or token: part of its parent's syntax, never a node of its own |
| `DeferKeyword` | structural | 166: keyword or token: part of its parent's syntax, never a node of its own |
| `QualifiedName` | rejected | 167: namespaces (qualified names) |
| `ComputedPropertyName` | rejected | 168: computed property names (objects, classes) |
| `TypeParameter` | rejected | 169: generics |
| `Parameter` | js | 170: a parameter: emitted without its type; `this` parameters are rejected |
| `Decorator` | rejected | 171: decorators |
| `PropertySignature` | rejected | 172: interfaces and object types |
| `PropertyDeclaration` | rejected | 173: classes |
| `MethodSignature` | rejected | 174: interfaces and object types |
| `MethodDeclaration` | rejected | 175: classes |
| `ClassStaticBlockDeclaration` | rejected | 176: classes |
| `Constructor` | rejected | 177: classes |
| `GetAccessor` | rejected | 178: classes |
| `SetAccessor` | rejected | 179: classes |
| `CallSignature` | rejected | 180: interfaces and object types |
| `ConstructSignature` | rejected | 181: interfaces and object types |
| `IndexSignature` | rejected | 182: interfaces and object types |
| `TypePredicate` | rejected | 183: type predicates |
| `TypeReference` | erased | 184: a type: erased by tsc (the parameter kinds it gives bound the signature) |
| `FunctionType` | rejected | 185: function types |
| `ConstructorType` | rejected | 186: function types |
| `TypeQuery` | rejected | 187: typeof types |
| `TypeLiteral` | rejected | 188: interfaces and object types |
| `ArrayType` | erased | 189: a type: erased by tsc (the parameter kinds it gives bound the signature) |
| `TupleType` | erased | 190: a type: erased by tsc (the parameter kinds it gives bound the signature) |
| `OptionalType` | rejected | 191: optional and rest tuple elements |
| `RestType` | rejected | 192: optional and rest tuple elements |
| `UnionType` | erased | 193: a type: erased by tsc (the parameter kinds it gives bound the signature) |
| `IntersectionType` | rejected | 194: intersection types |
| `ConditionalType` | rejected | 195: conditional types |
| `InferType` | rejected | 196: conditional types |
| `ParenthesizedType` | erased | 197: a type: erased by tsc (the parameter kinds it gives bound the signature) |
| `ThisType` | rejected | 198: this types |
| `TypeOperator` | rejected | 199: type operators (keyof, readonly, unique) |
| `IndexedAccessType` | rejected | 200: indexed access types |
| `MappedType` | rejected | 201: mapped types |
| `LiteralType` | erased | 202: a type: erased by tsc (the parameter kinds it gives bound the signature) |
| `NamedTupleMember` | erased | 203: a type: erased by tsc (the parameter kinds it gives bound the signature) |
| `TemplateLiteralType` | rejected | 204: template literal types |
| `TemplateLiteralTypeSpan` | rejected | 205: template literal types |
| `ImportType` | rejected | 206: modules (import types) |
| `ObjectBindingPattern` | rejected | 207: object destructuring |
| `ArrayBindingPattern` | js | 208: classified by js2lhl on the emitted JavaScript |
| `BindingElement` | js | 209: classified by js2lhl on the emitted JavaScript |
| `ArrayLiteralExpression` | js | 210: classified by js2lhl on the emitted JavaScript |
| `ObjectLiteralExpression` | rejected | 211: objects |
| `PropertyAccessExpression` | js | 212: classified by js2lhl on the emitted JavaScript |
| `ElementAccessExpression` | js | 213: classified by js2lhl on the emitted JavaScript |
| `CallExpression` | js | 214: classified by js2lhl on the emitted JavaScript |
| `NewExpression` | js | 215: classified by js2lhl on the emitted JavaScript |
| `TaggedTemplateExpression` | js | 216: classified by js2lhl on the emitted JavaScript |
| `TypeAssertionExpression` | rejected | 217: type assertions (<T>e) |
| `ParenthesizedExpression` | js | 218: classified by js2lhl on the emitted JavaScript |
| `FunctionExpression` | js | 219: classified by js2lhl on the emitted JavaScript |
| `ArrowFunction` | js | 220: classified by js2lhl on the emitted JavaScript |
| `DeleteExpression` | js | 221: classified by js2lhl on the emitted JavaScript |
| `TypeOfExpression` | js | 222: classified by js2lhl on the emitted JavaScript |
| `VoidExpression` | js | 223: classified by js2lhl on the emitted JavaScript |
| `AwaitExpression` | js | 224: classified by js2lhl on the emitted JavaScript |
| `PrefixUnaryExpression` | js | 225: classified by js2lhl on the emitted JavaScript |
| `PostfixUnaryExpression` | js | 226: classified by js2lhl on the emitted JavaScript |
| `BinaryExpression` | js | 227: classified by js2lhl on the emitted JavaScript |
| `ConditionalExpression` | js | 228: classified by js2lhl on the emitted JavaScript |
| `TemplateExpression` | js | 229: classified by js2lhl on the emitted JavaScript |
| `YieldExpression` | js | 230: classified by js2lhl on the emitted JavaScript |
| `SpreadElement` | js | 231: classified by js2lhl on the emitted JavaScript |
| `ClassExpression` | rejected | 232: classes |
| `OmittedExpression` | js | 233: classified by js2lhl on the emitted JavaScript |
| `ExpressionWithTypeArguments` | rejected | 234: instantiation expressions |
| `AsExpression` | rejected | 235: as (type assertions) |
| `NonNullExpression` | rejected | 236: non-null assertions (!) |
| `MetaProperty` | js | 237: classified by js2lhl on the emitted JavaScript |
| `SyntheticExpression` | rejected | 238: compiler-internal node (not produced by parsing a .ts file) |
| `SatisfiesExpression` | rejected | 239: satisfies |
| `TemplateSpan` | js | 240: classified by js2lhl on the emitted JavaScript |
| `SemicolonClassElement` | rejected | 241: classes |
| `Block` | js | 242: classified by js2lhl on the emitted JavaScript |
| `EmptyStatement` | js | 243: classified by js2lhl on the emitted JavaScript |
| `VariableStatement` | js | 244: classified by js2lhl on the emitted JavaScript |
| `ExpressionStatement` | js | 245: classified by js2lhl on the emitted JavaScript |
| `IfStatement` | js | 246: classified by js2lhl on the emitted JavaScript |
| `DoStatement` | js | 247: classified by js2lhl on the emitted JavaScript |
| `WhileStatement` | js | 248: classified by js2lhl on the emitted JavaScript |
| `ForStatement` | js | 249: classified by js2lhl on the emitted JavaScript |
| `ForInStatement` | js | 250: classified by js2lhl on the emitted JavaScript |
| `ForOfStatement` | js | 251: classified by js2lhl on the emitted JavaScript |
| `ContinueStatement` | js | 252: classified by js2lhl on the emitted JavaScript |
| `BreakStatement` | js | 253: classified by js2lhl on the emitted JavaScript |
| `ReturnStatement` | js | 254: classified by js2lhl on the emitted JavaScript |
| `WithStatement` | js | 255: classified by js2lhl on the emitted JavaScript |
| `SwitchStatement` | js | 256: classified by js2lhl on the emitted JavaScript |
| `LabeledStatement` | js | 257: classified by js2lhl on the emitted JavaScript |
| `ThrowStatement` | js | 258: classified by js2lhl on the emitted JavaScript |
| `TryStatement` | js | 259: classified by js2lhl on the emitted JavaScript |
| `DebuggerStatement` | js | 260: classified by js2lhl on the emitted JavaScript |
| `VariableDeclaration` | js | 261: classified by js2lhl on the emitted JavaScript |
| `VariableDeclarationList` | js | 262: classified by js2lhl on the emitted JavaScript |
| `FunctionDeclaration` | js | 263: classified by js2lhl on the emitted JavaScript |
| `ClassDeclaration` | rejected | 264: classes |
| `InterfaceDeclaration` | rejected | 265: interfaces |
| `TypeAliasDeclaration` | erased | 266: a type alias: erased by tsc |
| `EnumDeclaration` | rejected | 267: enums |
| `ModuleDeclaration` | rejected | 268: namespaces |
| `ModuleBlock` | rejected | 269: namespaces |
| `CaseBlock` | js | 270: classified by js2lhl on the emitted JavaScript |
| `NamespaceExportDeclaration` | rejected | 271: namespaces |
| `ImportEqualsDeclaration` | rejected | 272: modules (import) |
| `ImportDeclaration` | rejected | 273: modules (import) |
| `ImportClause` | rejected | 274: modules (import) |
| `NamespaceImport` | rejected | 275: modules (import) |
| `NamedImports` | rejected | 276: modules (import) |
| `ImportSpecifier` | rejected | 277: modules (import) |
| `ExportAssignment` | rejected | 278: modules (export) |
| `ExportDeclaration` | rejected | 279: modules (export) |
| `NamedExports` | rejected | 280: modules (export) |
| `NamespaceExport` | rejected | 281: modules (export) |
| `ExportSpecifier` | rejected | 282: modules (export) |
| `MissingDeclaration` | rejected | 283: a declaration tsc could not parse |
| `ExternalModuleReference` | rejected | 284: modules (import) |
| `JsxElement` | rejected | 285: JSX |
| `JsxSelfClosingElement` | rejected | 286: JSX |
| `JsxOpeningElement` | rejected | 287: JSX |
| `JsxClosingElement` | rejected | 288: JSX |
| `JsxFragment` | rejected | 289: JSX |
| `JsxOpeningFragment` | rejected | 290: JSX |
| `JsxClosingFragment` | rejected | 291: JSX |
| `JsxAttribute` | rejected | 292: JSX |
| `JsxAttributes` | rejected | 293: JSX |
| `JsxSpreadAttribute` | rejected | 294: JSX |
| `JsxExpression` | rejected | 295: JSX |
| `JsxNamespacedName` | rejected | 296: JSX |
| `CaseClause` | js | 297: classified by js2lhl on the emitted JavaScript |
| `DefaultClause` | js | 298: classified by js2lhl on the emitted JavaScript |
| `HeritageClause` | rejected | 299: classes |
| `CatchClause` | js | 300: classified by js2lhl on the emitted JavaScript |
| `ImportAttributes` | rejected | 301: modules (import) |
| `ImportAttribute` | rejected | 302: modules (import) |
| `PropertyAssignment` | rejected | 303: objects |
| `ShorthandPropertyAssignment` | rejected | 304: objects |
| `SpreadAssignment` | rejected | 305: objects |
| `EnumMember` | rejected | 306: enums |
| `SourceFile` | structural | 307: the file |
| `JSDocTypeExpression` | structural | 308: JSDoc: a comment, no meaning in a .ts file |
| `JSDocNameReference` | structural | 309: JSDoc: a comment, no meaning in a .ts file |
| `JSDocAllType` | structural | 310: JSDoc: a comment, no meaning in a .ts file |
| `JSDocNullableType` | structural | 311: JSDoc: a comment, no meaning in a .ts file |
| `JSDocNonNullableType` | structural | 312: JSDoc: a comment, no meaning in a .ts file |
| `JSDocOptionalType` | structural | 313: JSDoc: a comment, no meaning in a .ts file |
| `JSDocVariadicType` | structural | 314: JSDoc: a comment, no meaning in a .ts file |
| `JSDoc` | structural | 315: JSDoc: a comment, no meaning in a .ts file |
| `JSDocText` | structural | 316: JSDoc: a comment, no meaning in a .ts file |
| `JSDocTypeLiteral` | structural | 317: JSDoc: a comment, no meaning in a .ts file |
| `JSDocSignature` | structural | 318: JSDoc: a comment, no meaning in a .ts file |
| `JSDocLink` | structural | 319: JSDoc: a comment, no meaning in a .ts file |
| `JSDocLinkCode` | structural | 320: JSDoc: a comment, no meaning in a .ts file |
| `JSDocLinkPlain` | structural | 321: JSDoc: a comment, no meaning in a .ts file |
| `JSDocUnknownTag` | structural | 322: JSDoc: a comment, no meaning in a .ts file |
| `JSDocAugmentsTag` | structural | 323: JSDoc: a comment, no meaning in a .ts file |
| `JSDocImplementsTag` | structural | 324: JSDoc: a comment, no meaning in a .ts file |
| `JSDocDeprecatedTag` | structural | 325: JSDoc: a comment, no meaning in a .ts file |
| `JSDocPublicTag` | structural | 326: JSDoc: a comment, no meaning in a .ts file |
| `JSDocPrivateTag` | structural | 327: JSDoc: a comment, no meaning in a .ts file |
| `JSDocProtectedTag` | structural | 328: JSDoc: a comment, no meaning in a .ts file |
| `JSDocReadonlyTag` | structural | 329: JSDoc: a comment, no meaning in a .ts file |
| `JSDocOverrideTag` | structural | 330: JSDoc: a comment, no meaning in a .ts file |
| `JSDocCallbackTag` | structural | 331: JSDoc: a comment, no meaning in a .ts file |
| `JSDocOverloadTag` | structural | 332: JSDoc: a comment, no meaning in a .ts file |
| `JSDocParameterTag` | structural | 333: JSDoc: a comment, no meaning in a .ts file |
| `JSDocReturnTag` | structural | 334: JSDoc: a comment, no meaning in a .ts file |
| `JSDocThisTag` | structural | 335: JSDoc: a comment, no meaning in a .ts file |
| `JSDocTypeTag` | structural | 336: JSDoc: a comment, no meaning in a .ts file |
| `JSDocTemplateTag` | structural | 337: JSDoc: a comment, no meaning in a .ts file |
| `JSDocTypedefTag` | structural | 338: JSDoc: a comment, no meaning in a .ts file |
| `JSDocSeeTag` | structural | 339: JSDoc: a comment, no meaning in a .ts file |
| `JSDocPropertyTag` | structural | 340: JSDoc: a comment, no meaning in a .ts file |
| `JSDocThrowsTag` | structural | 341: JSDoc: a comment, no meaning in a .ts file |
| `JSDocSatisfiesTag` | structural | 342: JSDoc: a comment, no meaning in a .ts file |
| `JSDocImportTag` | structural | 343: JSDoc: a comment, no meaning in a .ts file |
| `SyntaxList` | rejected | 344: compiler-internal node (not produced by parsing a .ts file) |
| `JSTypeAliasDeclaration` | rejected | 345: compiler-internal node (not produced by parsing a .ts file) |
| `JSImportDeclaration` | rejected | 346: compiler-internal node (not produced by parsing a .ts file) |
| `NotEmittedStatement` | rejected | 347: compiler-internal node (not produced by parsing a .ts file) |
| `PartiallyEmittedExpression` | rejected | 348: compiler-internal node (not produced by parsing a .ts file) |
| `SyntheticReferenceExpression` | rejected | 349: compiler-internal node (not produced by parsing a .ts file) |
| `NotEmittedTypeElement` | rejected | 350: compiler-internal node (not produced by parsing a .ts file) |
| `Count` | structural | 351: the enum's bound, not a kind |

| Alias | Value of |
|---|---|
| `FirstToken` = `Unknown` |
| `FirstTriviaToken` = `SingleLineCommentTrivia` |
| `LastTriviaToken` = `ConflictMarkerTrivia` |
| `FirstLiteralToken` = `NumericLiteral` |
| `LastLiteralToken` = `NoSubstitutionTemplateLiteral` |
| `FirstTemplateToken` = `NoSubstitutionTemplateLiteral` |
| `LastTemplateToken` = `TemplateTail` |
| `FirstPunctuation` = `OpenBraceToken` |
| `FirstBinaryOperator` = `LessThanToken` |
| `LastUnaryOperator` = `TildeToken` |
| `FirstAssignment` = `EqualsToken` |
| `FirstCompoundAssignment` = `PlusEqualsToken` |
| `LastAssignment` = `CaretEqualsToken` |
| `LastCompoundAssignment` = `CaretEqualsToken` |
| `LastPunctuation` = `CaretEqualsToken` |
| `LastBinaryOperator` = `CaretEqualsToken` |
| `FirstReservedWord` = `BreakKeyword` |
| `FirstKeyword` = `BreakKeyword` |
| `LastReservedWord` = `WithKeyword` |
| `FirstFutureReservedWord` = `ImplementsKeyword` |
| `LastFutureReservedWord` = `YieldKeyword` |
| `FirstContextualKeyword` = `AbstractKeyword` |
| `LastKeyword` = `DeferKeyword` |
| `LastToken` = `DeferKeyword` |
| `LastContextualKeyword` = `DeferKeyword` |
| `FirstNode` = `QualifiedName` |
| `FirstTypeNode` = `TypePredicate` |
| `LastTypeNode` = `ImportType` |
| `FirstStatement` = `VariableStatement` |
| `LastStatement` = `DebuggerStatement` |
| `FirstJSDocNode` = `JSDocTypeExpression` |
| `FirstJSDocTagNode` = `JSDocUnknownTag` |
| `LastJSDocNode` = `JSDocImportTag` |
| `LastJSDocTagNode` = `JSDocImportTag` |
