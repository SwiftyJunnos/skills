# What `gotolhl` accepts

The frontend policy (`AGENTS.md`, policy 1, "Fail-closed"): every construct is
either **rejected** with a reason or **modelled correctly**, where correct means
agreement with the pinned gc (`../oracle.toml`) on every conformance program.
This table classifies the whole AST of the pinned toolchain (go1.27.2): every
`go/ast` type implementing `ast.Node`, every `go/token` operator, every
predeclared identifier, as `gotolhl --kinds` lists them by program. The table
is `gotolhl/table.go`; `Conformance/features_test.py` checks it against the
toolchain's list and against this file, and every `Conformance/reject/`
program against its `expect-reject:` reason.

Verdicts:

- **modelled**: translated; its meaning is the Lean semantics' (`../Semantics/`).
- **structural**: no semantic content.
- **pattern**: admitted only in the form stated; any other form is rejected.
- **rejected**: refused, with the reason.

Beyond the per-kind table, the analyser enforces three rules that keep the
semantics' immutable value model and left-to-right order exact (`../README.md`):
the ownership rule for `append`, the evaluation-order rule, and no recursion
(and call chains of at most 64 functions). Literals are checked on their raw
token (no float, imaginary or rune literal, whatever its value).
Conversions (`int(x)`, `[]int(nil)`) are calls of a type: rejected. Constant
expressions are folded exactly by `go/types` (`go/constant`, the compiler's
arithmetic); their nodes are classified like any other.

Evidence: **HW** `Conformance/handwritten/*.go`, **R** `Conformance/reject/*.go`.


## AST nodes (`go/ast` types implementing `ast.Node`)

| Kind | Verdict | Reason / form |
|---|---|---|
| `node:ArrayType` | pattern | the type []int (no arrays) |
| `node:AssignStmt` | pattern | =, :=, +=, -=, *= to local variables and _ |
| `node:BadDecl` | rejected | syntax errors |
| `node:BadExpr` | rejected | syntax errors |
| `node:BadStmt` | rejected | syntax errors |
| `node:BasicLit` | pattern | integer literals in any base (raw token checked; float, imaginary and rune literals rejected), folded by go/types; a string only as panic's argument |
| `node:BinaryExpr` | pattern | the operators classified below |
| `node:BlockStmt` | modelled | a block |
| `node:BranchStmt` | pattern | break and continue without labels |
| `node:CallExpr` | pattern | a call of a top-level function or of len, min, append, panic |
| `node:CaseClause` | rejected | switch |
| `node:ChanType` | rejected | channels |
| `node:CommClause` | rejected | select |
| `node:Comment` | pattern | a comment; compiler directives (//go:, //line) are rejected |
| `node:CommentGroup` | pattern | comments; compiler directives (//go:, //line) are rejected |
| `node:CompositeLit` | pattern | []int{e, ...} without keys |
| `node:DeclStmt` | pattern | a var or const declaration |
| `node:DeferStmt` | rejected | defer |
| `node:Directive` | rejected | compiler directives |
| `node:Ellipsis` | pattern | append(s, t...) |
| `node:EmptyStmt` | structural | no effect |
| `node:ExprStmt` | pattern | a call of a top-level function, or panic(constant) |
| `node:Field` | pattern | a parameter or result of type int, bool or []int |
| `node:FieldList` | structural | parameters and results |
| `node:File` | structural | one file, package main, top-level functions only |
| `node:ForStmt` | modelled | for init; cond; post and for cond and for {} |
| `node:FuncDecl` | pattern | a top-level function without receiver or type parameters, not recursive, call chains of at most 64 functions, not main or init, not named like a predeclared identifier or lhl... |
| `node:FuncLit` | rejected | function literals (closures) |
| `node:FuncType` | pattern | parameter and result types int, bool, []int |
| `node:GenDecl` | pattern | var and const declarations inside a function |
| `node:GoStmt` | rejected | goroutines |
| `node:Ident` | pattern | a local variable, a top-level function as callee, a constant, nil, or a predeclared identifier of the slice; ASCII names only ([A-Za-z_][A-Za-z0-9_]*), others are rejected |
| `node:IfStmt` | modelled | if, with an init statement and else |
| `node:ImportSpec` | rejected | imports |
| `node:IncDecStmt` | pattern | x++ and x-- on a local int |
| `node:IndexExpr` | pattern | s[i] on a []int, read only |
| `node:IndexListExpr` | rejected | generics |
| `node:InterfaceType` | rejected | interfaces |
| `node:KeyValueExpr` | rejected | keyed composite literals |
| `node:LabeledStmt` | rejected | labels |
| `node:MapType` | rejected | maps |
| `node:Package` | rejected | package-level type-checking units (not produced for one file) |
| `node:ParenExpr` | structural | grouping |
| `node:RangeStmt` | rejected | range loops |
| `node:ReturnStmt` | pattern | return of values, or a bare return of named results; not of a multi-valued call |
| `node:SelectStmt` | rejected | select |
| `node:SelectorExpr` | rejected | selectors (fields, methods, packages) |
| `node:SendStmt` | rejected | channels |
| `node:SliceExpr` | pattern | s[lo:hi] on a []int (two-index form) |
| `node:StarExpr` | rejected | pointers |
| `node:StructType` | rejected | structs |
| `node:SwitchStmt` | rejected | switch |
| `node:TypeAssertExpr` | rejected | type assertions |
| `node:TypeSpec` | rejected | type declarations |
| `node:TypeSwitchStmt` | rejected | type switches |
| `node:UnaryExpr` | pattern | the operators classified below |
| `node:ValueSpec` | pattern | var x T, var x = e, var a, b = f(), const c = e |

## Operators and punctuation (`go/token`, `Token.IsOperator`)

| Kind | Verdict | Reason / form |
|---|---|---|
| `op:!` | modelled | bool negation |
| `op:!=` | pattern | on int and bool (slices compare only to nil: rejected) |
| `op:%` | rejected | remainder |
| `op:%=` | rejected | remainder |
| `op:&` | rejected | bitwise operators |
| `op:&&` | modelled | short-circuit and |
| `op:&=` | rejected | bitwise operators |
| `op:&^` | rejected | bitwise operators |
| `op:&^=` | rejected | bitwise operators |
| `op:(` | structural | punctuation |
| `op:)` | structural | punctuation |
| `op:*` | modelled | int multiplication, wrapping |
| `op:*=` | modelled | x = x * e on a local int |
| `op:+` | modelled | int addition, wrapping (also unary +) |
| `op:++` | modelled | x = x + 1 on a local int |
| `op:+=` | modelled | x = x + e on a local int |
| `op:,` | structural | punctuation |
| `op:-` | modelled | int subtraction and negation, wrapping |
| `op:--` | modelled | x = x - 1 on a local int |
| `op:-=` | modelled | x = x - e on a local int |
| `op:.` | rejected | selectors (fields, methods, packages) |
| `op:...` | pattern | append(s, t...) |
| `op:/` | rejected | division |
| `op:/=` | rejected | division |
| `op::` | pattern | the two-index slice expression |
| `op::=` | pattern | short variable declaration |
| `op:;` | structural | punctuation |
| `op:<` | modelled | on int |
| `op:<-` | rejected | channels |
| `op:<<` | rejected | shifts |
| `op:<<=` | rejected | shifts |
| `op:<=` | modelled | on int |
| `op:=` | pattern | assignment to local variables and _ |
| `op:==` | pattern | on int and bool (slices compare only to nil: rejected) |
| `op:>` | modelled | on int |
| `op:>=` | modelled | on int |
| `op:>>` | rejected | shifts |
| `op:>>=` | rejected | shifts |
| `op:[` | structural | punctuation |
| `op:]` | structural | punctuation |
| `op:^` | rejected | bitwise operators |
| `op:^=` | rejected | bitwise operators |
| `op:{` | structural | punctuation |
| `op:|` | rejected | bitwise operators |
| `op:|=` | rejected | bitwise operators |
| `op:||` | modelled | short-circuit or |
| `op:}` | structural | punctuation |
| `op:~` | rejected | generics |

## Predeclared identifiers (`types.Universe`)

| Kind | Verdict | Reason / form |
|---|---|---|
| `id:any` | rejected | interfaces |
| `id:append` | pattern | x = append(x, ...) on an owned local (README, Aliasing) |
| `id:bool` | modelled | true and false |
| `id:byte` | rejected | integer types other than int |
| `id:cap` | rejected | cap (capacity after append is the compiler's choice) |
| `id:clear` | rejected | clear |
| `id:close` | rejected | channels |
| `id:comparable` | rejected | generics |
| `id:complex` | rejected | complex numbers |
| `id:complex128` | rejected | complex numbers |
| `id:complex64` | rejected | complex numbers |
| `id:copy` | rejected | copy (writes into a backing array) |
| `id:delete` | rejected | maps |
| `id:error` | rejected | interfaces |
| `id:false` | modelled | constant |
| `id:float32` | rejected | floating point |
| `id:float64` | rejected | floating point |
| `id:imag` | rejected | complex numbers |
| `id:int` | modelled | 64-bit two's complement, wrapping |
| `id:int16` | rejected | integer types other than int |
| `id:int32` | rejected | integer types other than int |
| `id:int64` | rejected | integer types other than int |
| `id:int8` | rejected | integer types other than int |
| `id:iota` | rejected | iota |
| `id:len` | modelled | len of a []int |
| `id:make` | rejected | make |
| `id:max` | rejected | max |
| `id:min` | modelled | min of ints |
| `id:new` | rejected | pointers |
| `id:nil` | pattern | the nil []int (no == nil comparison) |
| `id:panic` | pattern | panic(constant) as a statement |
| `id:print` | rejected | output (print, println) |
| `id:println` | rejected | output (print, println) |
| `id:real` | rejected | complex numbers |
| `id:recover` | rejected | recover |
| `id:rune` | rejected | integer types other than int |
| `id:string` | rejected | strings |
| `id:true` | modelled | constant |
| `id:uint` | rejected | integer types other than int |
| `id:uint16` | rejected | integer types other than int |
| `id:uint32` | rejected | integer types other than int |
| `id:uint64` | rejected | integer types other than int |
| `id:uint8` | rejected | integer types other than int |
| `id:uintptr` | rejected | integer types other than int |
