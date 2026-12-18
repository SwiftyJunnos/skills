# Swift frontend: AST node kinds

Every concrete AST node kind of the pinned compiler (Swift 6.4.0, `upstream_commit`
of `oracle.toml`): the nodes of `include/swift/AST/{Expr,Stmt,Decl,Pattern}Nodes.def`,
by the `_kind` name `lib/AST/ASTDumper.cpp` gives each in the JSON dump, with its
verdict in `Frontend/kinds.py`. `Frontend/nodedefs.py` lists them by program from the
sha256-pinned sources; `Conformance/features_test.py` checks the list against this
table and `kinds.NODES`. A node of a kind not in the table, or a dump object that is
neither a node nor a known helper (arguments, names, substitutions, conformances), is
a rejection.

Verdicts: **modelled** (translated with its full meaning), **pattern** (only in the
shapes named; any other use is a rejection naming it), **structural** (no run-time
meaning of its own), **rejected** (a rejection naming the group). Calls and
operators are further classified by the USR the type checker resolved: anything not
named in the `call_expr`/`binary_expr` rows is a rejection
(`function <name> (<usr>) outside the slice`), and so are types outside `Int`,
`Bool`, `Int?`, `[Int]`, `ArraySlice<Int>`, unlabeled tuples of these and `()`.

Totals: 189 kinds: 8 modelled, 37 pattern, 3 structural, 141 rejected.

| Kind | Category | Node | Verdict | Shapes or reason |
|---|---|---|---|---|
| `accessor_decl` | Decl | Accessor | rejected | classes, structs, enums, protocols, extensions and their members |
| `associated_type_decl` | Decl | AssociatedType | rejected | classes, structs, enums, protocols, extensions and their members |
| `builtin_tuple_decl` | Decl | BuiltinTuple | rejected | classes, structs, enums, protocols, extensions and their members |
| `class_decl` | Decl | Class | rejected | classes, structs, enums, protocols, extensions and their members |
| `constructor_decl` | Decl | Constructor | rejected | classes, structs, enums, protocols, extensions and their members |
| `destructor_decl` | Decl | Destructor | rejected | classes, structs, enums, protocols, extensions and their members |
| `enum_case_decl` | Decl | EnumCase | rejected | classes, structs, enums, protocols, extensions and their members |
| `enum_decl` | Decl | Enum | rejected | classes, structs, enums, protocols, extensions and their members |
| `enum_element_decl` | Decl | EnumElement | rejected | classes, structs, enums, protocols, extensions and their members |
| `extension_decl` | Decl | Extension | rejected | classes, structs, enums, protocols, extensions and their members |
| `func_decl` | Decl | Func | pattern | a top-level function: plain name (not `main`, `Swift`, `print`, `lhl*`), not overloaded; unlabeled parameters; no generics, throws, async, attributes; slice parameter types other than `ArraySlice<Int>`, slice result types |
| `generic_type_param` | Decl | GenericTypeParam | rejected | generics, opaque and existential types |
| `import_decl` | Decl | Import | rejected | imports, operators, macros and other top-level declarations |
| `infix_operator_decl` | Decl | InfixOperator | rejected | imports, operators, macros and other top-level declarations |
| `macro_decl` | Decl | Macro | rejected | imports, operators, macros and other top-level declarations |
| `macro_expansion_decl` | Decl | MacroExpansion | rejected | imports, operators, macros and other top-level declarations |
| `missing_decl` | Decl | Missing | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `missing_member_decl` | Decl | MissingMember | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `module` | Decl | Module | rejected | imports, operators, macros and other top-level declarations |
| `opaque_type` | Decl | OpaqueType | rejected | generics, opaque and existential types |
| `parameter` | Decl | Param | pattern | `_ x: T` or `_: T` (unnamed: its slot is never read) with a slice type: no label, default, `inout` or variadic |
| `pattern_binding_decl` | Decl | PatternBinding | pattern | `let`/`var` with an initializer, one name or a tuple of names |
| `postfix_operator_decl` | Decl | PostfixOperator | rejected | imports, operators, macros and other top-level declarations |
| `precedence_group_decl` | Decl | PrecedenceGroup | rejected | imports, operators, macros and other top-level declarations |
| `prefix_operator_decl` | Decl | PrefixOperator | rejected | imports, operators, macros and other top-level declarations |
| `protocol` | Decl | Protocol | rejected | classes, structs, enums, protocols, extensions and their members |
| `struct_decl` | Decl | Struct | rejected | classes, structs, enums, protocols, extensions and their members |
| `subscript_decl` | Decl | Subscript | rejected | classes, structs, enums, protocols, extensions and their members |
| `top_level_code_decl` | Decl | TopLevelCode | rejected | imports, operators, macros and other top-level declarations |
| `typealias` | Decl | TypeAlias | rejected | generics, opaque and existential types |
| `using_decl` | Decl | Using | rejected | imports, operators, macros and other top-level declarations |
| `var_decl` | Decl | Var | pattern | the local a binding declares: stored, no attributes other than the implicit ones |
| `abi_safe_conversion_expr` | Expr | ABISafeConversion | rejected | generics, opaque and existential types |
| `actor_isolation_erasure_expr` | Expr | ActorIsolationErasure | rejected | closures and function values |
| `any_hashable_erasure_expr` | Expr | AnyHashableErasure | rejected | generics, opaque and existential types |
| `applied_property_wrapper_expr` | Expr | AppliedPropertyWrapper | rejected | classes, structs, enums, protocols, extensions and their members |
| `archetype_to_super_expr` | Expr | ArchetypeToSuper | rejected | classes, structs, enums, protocols, extensions and their members |
| `array_expr` | Expr | Array | pattern | `[e1, ..., en]` of `Int` |
| `array_to_pointer` | Expr | ArrayToPointer | rejected | ownership and unsafe operators |
| `arrow` | Expr | Arrow | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `assign_expr` | Expr | Assign | pattern | `x = e`, `x[i] = e`, `_ = e` |
| `autoclosure_expr` | Expr | AutoClosure | pattern | the right side of `&&`, `||`, `??` and the arguments of `precondition`/`fatalError` (evaluated only as the library does) |
| `await_expr` | Expr | Await | rejected | concurrency |
| `binary_expr` | Expr | Binary | pattern | by USR: `+ - * / %` (trapping), `&+ &- &*`, `< <= > >= == !=`, `&& \|\|`, `??`, `..<`/`...` in loops and subscripts, `+` of arrays; `+= -= *= /= %=` on `Int` locals and elements, `+=` on `[Int]` locals as statements |
| `bind_optional_expr` | Expr | BindOptional | rejected | optional chaining |
| `boolean_literal_expr` | Expr | BooleanLiteral | modelled | `true`, `false` |
| `borrow_expr` | Expr | Borrow | rejected | ownership and unsafe operators |
| `bridge_from_objc_expr` | Expr | BridgeFromObjC | rejected | casts and type tests |
| `bridge_to_objc_expr` | Expr | BridgeToObjC | rejected | casts and type tests |
| `call_expr` | Expr | Call | pattern | calls of the file's functions (in order, no labels), `min`/`max` of two `Int`s, `Array(s)`, `Optional(e)`, `precondition`, `fatalError`, `x.append(e)`, `x.append(contentsOf: e)` as statements |
| `capture_list` | Expr | CaptureList | rejected | closures and function values |
| `class_metatype_to_object` | Expr | ClassMetatypeToObject | rejected | classes, structs, enums, protocols, extensions and their members |
| `closure_expr` | Expr | Closure | rejected | closures and function values |
| `code_completion_expr` | Expr | CodeCompletion | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `coerce_expr` | Expr | Coerce | rejected | casts and type tests |
| `collection_upcast_expr` | Expr | CollectionUpcastConversion | rejected | generics, opaque and existential types |
| `conditional_bridge_from_objc_expr` | Expr | ConditionalBridgeFromObjC | rejected | casts and type tests |
| `conditional_checked_cast_expr` | Expr | ConditionalCheckedCast | rejected | casts and type tests |
| `constructor_ref_call_expr` | Expr | ConstructorRefCall | pattern | `Array(s)` of an array or slice, `Optional(e)` of an `Int` |
| `consume_expr` | Expr | Consume | rejected | ownership and unsafe operators |
| `copy_expr` | Expr | Copy | rejected | ownership and unsafe operators |
| `covariant_function_conversion_expr` | Expr | CovariantFunctionConversion | rejected | generics, opaque and existential types |
| `covariant_return_conversion_expr` | Expr | CovariantReturnConversion | rejected | generics, opaque and existential types |
| `current_context_isolation_expr` | Expr | CurrentContextIsolation | rejected | concurrency |
| `declref_expr` | Expr | DeclRef | pattern | a local, by lexical scope; a callee or operator, by its USR |
| `default_argument_expr` | Expr | DefaultArgument | pattern | the defaulted `file:`/`line:` of `precondition`/`fatalError` |
| `derived_to_base_expr` | Expr | DerivedToBase | rejected | classes, structs, enums, protocols, extensions and their members |
| `destructure_tuple_expr` | Expr | DestructureTuple | rejected | generics, opaque and existential types |
| `dictionary_expr` | Expr | Dictionary | rejected | dictionaries |
| `differentiable_function` | Expr | DifferentiableFunction | rejected | closures and function values |
| `differentiable_function_extract_original` | Expr | DifferentiableFunctionExtractOriginal | rejected | closures and function values |
| `discard_assignment_expr` | Expr | DiscardAssignment | pattern | `_` in `_ = e` |
| `dot_self_expr` | Expr | DotSelf | rejected | classes, structs, enums, protocols, extensions and their members |
| `dot_syntax_base_ignored` | Expr | DotSyntaxBaseIgnored | pattern | a type qualifier that does nothing |
| `dot_syntax_call_expr` | Expr | DotSyntaxCall | pattern | an operator of a type (`Int.+`) or a method of an `[Int]` local (`append`) |
| `dynamic_member_ref_expr` | Expr | DynamicMemberRef | rejected | classes, structs, enums, protocols, extensions and their members |
| `dynamic_subscript_expr` | Expr | DynamicSubscript | rejected | classes, structs, enums, protocols, extensions and their members |
| `editor_placeholder_expr` | Expr | EditorPlaceholder | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `enum_is_case_expr` | Expr | EnumIsCase | rejected | classes, structs, enums, protocols, extensions and their members |
| `erasure_expr` | Expr | Erasure | rejected | generics, opaque and existential types |
| `error_expr` | Expr | Error | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `existential_metatype_to_object` | Expr | ExistentialMetatypeToObject | rejected | classes, structs, enums, protocols, extensions and their members |
| `extract_function_isolation` | Expr | ExtractFunctionIsolation | rejected | closures and function values |
| `float_literal_expr` | Expr | FloatLiteral | rejected | strings, characters and other literals |
| `force_try_expr` | Expr | ForceTry | rejected | errors: throw, try, do/catch, defer |
| `force_value_expr` | Expr | ForceValue | modelled | `o!` (traps on `nil`) |
| `forced_checked_cast_expr` | Expr | ForcedCheckedCast | rejected | casts and type tests |
| `foreign_object_conversion` | Expr | ForeignObjectConversion | rejected | casts and type tests |
| `function_conversion_expr` | Expr | FunctionConversion | structural | no run-time meaning (a callee's function type) |
| `inject_into_optional` | Expr | InjectIntoOptional | modelled | an `Int` where an `Int?` is expected |
| `inout_expr` | Expr | InOut | pattern | the target of a mutating operator or method (an `Int`/`[Int]` local, an element) |
| `inout_to_pointer` | Expr | InOutToPointer | rejected | ownership and unsafe operators |
| `integer_literal_expr` | Expr | IntegerLiteral | pattern | decimal `Int` literals (leading zeros included: `077` is 77), read from the source token (hex, binary, octal, underscores rejected), in range |
| `interpolated_string_literal_expr` | Expr | InterpolatedStringLiteral | rejected | strings, characters and other literals |
| `is_subtype_expr` | Expr | Is | rejected | casts and type tests |
| `key_path_dot_expr` | Expr | KeyPathDot | rejected | key paths |
| `keypath_application_expr` | Expr | KeyPathApplication | rejected | key paths |
| `keypath_expr` | Expr | KeyPath | rejected | key paths |
| `lazy_initializer_expr` | Expr | LazyInitializer | rejected | classes, structs, enums, protocols, extensions and their members |
| `linear_function` | Expr | LinearFunction | rejected | closures and function values |
| `linear_function_extract_original` | Expr | LinearFunctionExtractOriginal | rejected | closures and function values |
| `linear_to_differentiable_function` | Expr | LinearToDifferentiableFunction | rejected | closures and function values |
| `load_expr` | Expr | Load | structural | no run-time meaning (reading a `var`) |
| `macro_expansion_expr` | Expr | MacroExpansion | rejected | imports, operators, macros and other top-level declarations |
| `magic_identifier_literal_expr` | Expr | MagicIdentifierLiteral | rejected | strings, characters and other literals |
| `make_temporarily_escapable_expr` | Expr | MakeTemporarilyEscapable | rejected | closures and function values |
| `materialize_pack_expr` | Expr | MaterializePack | rejected | generics, opaque and existential types |
| `member_ref_expr` | Expr | MemberRef | pattern | `count`, `isEmpty`, `startIndex`, `endIndex` of `[Int]`/`ArraySlice<Int>`; `Int.max`, `Int.min` |
| `metatype_conversion_expr` | Expr | MetatypeConversion | rejected | classes, structs, enums, protocols, extensions and their members |
| `metatype_expr` | Expr | DynamicType | rejected | classes, structs, enums, protocols, extensions and their members |
| `nil_literal_expr` | Expr | NilLiteral | modelled | `nil` of `Int?` |
| `objc_selector_expr` | Expr | ObjCSelector | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `object_literal` | Expr | ObjectLiteral | rejected | strings, characters and other literals |
| `opaque_value_expr` | Expr | OpaqueValue | rejected | opaque values of desugared code (never translated: their sources are) |
| `open_existential_expr` | Expr | OpenExistential | rejected | generics, opaque and existential types |
| `optional_evaluation_expr` | Expr | OptionalEvaluation | rejected | optional chaining |
| `optional_try_expr` | Expr | OptionalTry | rejected | errors: throw, try, do/catch, defer |
| `other_constructor_ref_expr` | Expr | OtherConstructorDeclRef | rejected | classes, structs, enums, protocols, extensions and their members |
| `overloaded_decl_ref_expr` | Expr | OverloadedDeclRef | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `pack_element_expr` | Expr | PackElement | rejected | generics, opaque and existential types |
| `pack_expansion_expr` | Expr | PackExpansion | rejected | generics, opaque and existential types |
| `paren_expr` | Expr | Paren | modelled | `(e)` |
| `pointer_to_pointer` | Expr | PointerToPointer | rejected | ownership and unsafe operators |
| `postfix_unary_expr` | Expr | PostfixUnary | rejected | postfix operators and variadic arguments |
| `prefix_unary_expr` | Expr | PrefixUnary | pattern | `-x` (trapping on `Int.min`), `!b` |
| `property_wrapper_value_placeholder_expr` | Expr | PropertyWrapperValuePlaceholder | rejected | classes, structs, enums, protocols, extensions and their members |
| `protocol_metatype_to_object` | Expr | ProtocolMetatypeToObject | rejected | classes, structs, enums, protocols, extensions and their members |
| `rebind_self_in_constructor_expr` | Expr | RebindSelfInConstructor | rejected | classes, structs, enums, protocols, extensions and their members |
| `regex_literal_expr` | Expr | RegexLiteral | rejected | strings, characters and other literals |
| `sequence_expr` | Expr | Sequence | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `single_value_stmt_expr` | Expr | SingleValueStmt | rejected | expressions as statements (if/switch expressions) |
| `string_literal_expr` | Expr | StringLiteral | pattern | only as the message of `precondition`/`fatalError` |
| `string_to_pointer` | Expr | StringToPointer | rejected | ownership and unsafe operators |
| `subscript_expr` | Expr | Subscript | pattern | `a[i]`, `a[lo..<hi]` on `[Int]`/`ArraySlice<Int>`; `x[i] = e`, `x[i] op= e` on an `[Int]` local |
| `super_ref_expr` | Expr | SuperRef | rejected | classes, structs, enums, protocols, extensions and their members |
| `tap_expr` | Expr | Tap | rejected | strings, characters and other literals |
| `ternary_expr` | Expr | Ternary | modelled | `c ? a : b` |
| `try_expr` | Expr | Try | rejected | errors: throw, try, do/catch, defer |
| `tuple_element_expr` | Expr | TupleElement | modelled | `t.0` |
| `tuple_expr` | Expr | Tuple | pattern | `(e1, ..., en)` without labels; `()` |
| `type_expr` | Expr | Type | structural | no run-time meaning (the type of an operator or constant) |
| `type_join_expr` | Expr | TypeJoin | rejected | generics, opaque and existential types |
| `type_value_expr` | Expr | TypeValue | rejected | generics, opaque and existential types |
| `underlying_to_opaque_expr` | Expr | UnderlyingToOpaque | rejected | generics, opaque and existential types |
| `unevaluated_instance` | Expr | UnevaluatedInstance | rejected | classes, structs, enums, protocols, extensions and their members |
| `unreachable` | Expr | Unreachable | rejected | generics, opaque and existential types |
| `unresolved_decl_ref_expr` | Expr | UnresolvedDeclRef | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `unresolved_dot_expr` | Expr | UnresolvedDot | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `unresolved_member_chain_expr` | Expr | UnresolvedMemberChainResult | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `unresolved_member_expr` | Expr | UnresolvedMember | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `unresolved_pattern_expr` | Expr | UnresolvedPattern | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `unresolved_specialize_expr` | Expr | UnresolvedSpecialize | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `unsafe_cast_expr` | Expr | UnsafeCast | rejected | generics, opaque and existential types |
| `unsafe_expr` | Expr | Unsafe | rejected | ownership and unsafe operators |
| `vararg_expansion_expr` | Expr | VarargExpansion | rejected | postfix operators and variadic arguments |
| `pattern_any` | Pattern | Any | pattern | `_` in a binding or loop |
| `pattern_binding` | Pattern | Binding | pattern | `let`/`var` of an optional binding |
| `pattern_bool` | Pattern | Bool | rejected | switch |
| `pattern_enum_element` | Pattern | EnumElement | rejected | classes, structs, enums, protocols, extensions and their members |
| `pattern_expr` | Pattern | Expr | rejected | switch |
| `pattern_is` | Pattern | Is | rejected | switch |
| `pattern_named` | Pattern | Named | pattern | a name in a binding, parameter or loop |
| `pattern_opaque` | Pattern | Opaque | rejected | opaque values of desugared code (never translated: their sources are) |
| `pattern_optional_some` | Pattern | OptionalSome | pattern | `let x = e` in a condition (an optional binding) |
| `pattern_paren` | Pattern | Paren | pattern | `(x)` around a pattern in a binding, a tuple pattern or a loop |
| `pattern_tuple` | Pattern | Tuple | pattern | `(a, b)` of names (or `_`) in a binding |
| `pattern_typed` | Pattern | Typed | pattern | `x: T` in a binding |
| `<Stmt.Opaque>` | Stmt | Opaque | rejected | unchecked or error nodes (never in a program the compiler builds) |
| `brace_stmt` | Stmt | Brace | modelled | a block (a new scope) |
| `break_stmt` | Stmt | Break | pattern | `break` of the innermost loop (no label) |
| `case_stmt` | Stmt | Case | rejected | switch |
| `continue_stmt` | Stmt | Continue | pattern | `continue` of the innermost loop (no label) |
| `defer_stmt` | Stmt | Defer | rejected | errors: throw, try, do/catch, defer |
| `discard_stmt` | Stmt | Discard | rejected | classes, structs, enums, protocols, extensions and their members |
| `do_catch_stmt` | Stmt | DoCatch | rejected | errors: throw, try, do/catch, defer |
| `do_stmt` | Stmt | Do | rejected | errors: throw, try, do/catch, defer |
| `fail_stmt` | Stmt | Fail | rejected | classes, structs, enums, protocols, extensions and their members |
| `fallthrough_stmt` | Stmt | Fallthrough | rejected | switch |
| `for_each_stmt` | Stmt | ForEach | pattern | `for x in lo..<hi`, `for x in lo...hi` (`lo > hi` traps), `for x in a` over `[Int]` or `ArraySlice<Int>`; no `where`, label, `case`, `await`, `try` |
| `guard_stmt` | Stmt | Guard | pattern | `guard c1, ..., cn else { }` (bindings stay in scope after it) |
| `if_stmt` | Stmt | If | pattern | `if c1, ..., cn { } else { }`: Boolean conditions and `let`/`var x = e` optional bindings |
| `pound_assert` | Stmt | PoundAssert | rejected | imports, operators, macros and other top-level declarations |
| `repeat_while_stmt` | Stmt | RepeatWhile | pattern | `repeat { } while c` (`continue` goes to the condition); no label |
| `return_stmt` | Stmt | Return | pattern | `return`, `return e` |
| `switch_stmt` | Stmt | Switch | rejected | switch |
| `then_stmt` | Stmt | Then | rejected | expressions as statements (if/switch expressions) |
| `throw_stmt` | Stmt | Throw | rejected | errors: throw, try, do/catch, defer |
| `while_stmt` | Stmt | While | pattern | `while c1, ..., cn { }` (Boolean conditions and optional bindings); no label |
| `yield_stmt` | Stmt | Yield | rejected | coroutines (yield) |
