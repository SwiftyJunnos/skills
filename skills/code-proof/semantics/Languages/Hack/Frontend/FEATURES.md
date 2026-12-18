# Hack frontend: feature classification

Every AST kind, token kind and trivia kind of the pinned parser
(`hh_parse --schema`, schema
`2026-10-06-0001`: 187 AST kinds, 211 token kinds, 9 trivia kinds), with its
verdict in `Frontend/hack2lhl.py` (`NODES`, `TOKENS_HANDLED`, `TRIVIA_HANDLED`).
`Conformance/features_test.py` checks that these tables equal the schema and
the frontend. **handled**: translated (with the frontend's static rules, see
the README); **structural**: no meaning of its own (tokens, lists, missing
children); **rejected**: exit 3 with the reason given, before translation.

Beyond the syntax kinds, the frontend rejects (README, "Limits"): programs the
pinned HHVM (`hhvm -l`) or typechecker (`hh_server --check`) refuse; non-ASCII
source; a `<?hh` header; calls of any function other than the program's own,
`C\count`, `Vec\slice`, `Vec\concat`, and `min` inside `(int)min(...)`; names
other than `PHP_INT_MAX`/`PHP_INT_MIN`; exception classes other than the twelve
SPL ones listed in `EXCEPTIONS`; types other than `int`, `bool`, `?int`,
`vec<int>`, tuples of these (results) and `void`; coercion positions (an operand
not statically of the modelled type); recursion; and the resource bounds.

## AST kinds

| Kind | Verdict | Reason |
|---|---|---|
| `end_of_file` | handled |  |
| `script` | handled |  |
| `qualified_name` | handled |  |
| `module_name` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `simple_type_specifier` | handled |  |
| `literal_expression` | handled |  |
| `prefixed_string_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `prefixed_code_expression` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `variable_expression` | handled |  |
| `pipe_variable_expression` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `file_attribute_specification` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `enum_declaration` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `enum_use` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `enumerator` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `enum_class_declaration` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `enum_class_enumerator` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `alias_declaration` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `context_alias_declaration` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `case_type_declaration` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `case_type_variant` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `property_declaration` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `property_declarator` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `namespace_declaration` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `namespace_declaration_header` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `namespace_body` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `namespace_empty_body` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `namespace_use_declaration` | handled |  |
| `namespace_group_use_declaration` | handled |  |
| `namespace_use_clause` | handled |  |
| `function_declaration` | handled |  |
| `function_declaration_header` | handled |  |
| `contexts` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `where_clause` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `where_constraint` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `methodish_declaration` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `methodish_trait_resolution` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `classish_declaration` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `class_alias_declaration` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `classish_body` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `trait_use` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `require_clause` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `require_clause_constraint` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `const_declaration` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `constant_declarator` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `type_const_declaration` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `context_const_declaration` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `decorated_expression` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `named_argument` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `parameter_declaration` | handled |  |
| `old_attribute_specification` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `inclusion_expression` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `inclusion_directive` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `compound_statement` | handled |  |
| `expression_statement` | handled |  |
| `markup_section` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `markup_suffix` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `unset_statement` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `using_statement_block_scoped` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `using_statement_function_scoped` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `while_statement` | handled |  |
| `if_statement` | handled |  |
| `else_clause` | handled |  |
| `try_statement` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `catch_clause` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `finally_clause` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `do_statement` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `for_statement` | handled |  |
| `foreach_statement` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `switch_statement` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `switch_section` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `switch_fallthrough` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `case_label` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `default_label` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `match_statement` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `match_statement_arm` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `return_statement` | handled |  |
| `yield_break_statement` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `throw_statement` | handled |  |
| `break_statement` | handled |  |
| `continue_statement` | handled |  |
| `echo_statement` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `concurrent_statement` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `simple_initializer` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `anonymous_class` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `anonymous_function` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `anonymous_function_use_clause` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `variable_pattern` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `constructor_pattern` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `refinement_pattern` | rejected | statements outside the slice (switch, match, try, foreach, do, echo, unset, using) |
| `lambda_expression` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `lambda_signature` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `cast_expression` | handled |  |
| `scope_resolution_expression` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `member_selection_expression` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `safe_member_selection_expression` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `embedded_member_selection_expression` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `yield_expression` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `prefix_unary_expression` | handled |  |
| `postfix_unary_expression` | handled |  |
| `binary_expression` | handled |  |
| `is_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `as_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `nullable_as_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `upcast_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `conditional_expression` | handled |  |
| `eval_expression` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `isset_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `nameof_expression` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `function_call_expression` | handled |  |
| `function_pointer_expression` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `parenthesized_expression` | handled |  |
| `braced_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `et_splice_expression` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `embedded_braced_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `list_expression` | handled |  |
| `collection_literal_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `object_creation_expression` | handled |  |
| `constructor_call` | handled |  |
| `darray_intrinsic_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `dictionary_intrinsic_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `keyset_intrinsic_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `varray_intrinsic_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `vector_intrinsic_expression` | handled |  |
| `element_initializer` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `subscript_expression` | handled |  |
| `embedded_subscript_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `awaitable_creation_expression` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `xhp_children_declaration` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `xhp_children_parenthesized_list` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `xhp_category_declaration` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `xhp_enum_type` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `xhp_lateinit` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `xhp_required` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `xhp_class_attribute_declaration` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `xhp_class_attribute` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `xhp_simple_class_attribute` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `xhp_simple_attribute` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `xhp_spread_attribute` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `xhp_open` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `xhp_expression` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `xhp_close` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `type_constant` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `vector_type_specifier` | handled |  |
| `keyset_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `tuple_type_explicit_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `varray_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `function_ctx_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `type_parameter` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `type_constraint` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `context_constraint` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `darray_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `dictionary_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `closure_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `closure_parameter_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `tuple_or_union_or_intersection_element_type_specifier` | handled |  |
| `type_refinement` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `type_in_refinement` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `ctx_in_refinement` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `classname_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `class_ptr_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `field_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `absent_field_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `field_initializer` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `shape_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `shape_splat_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `shape_splat_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `shape_expression` | rejected | expressions outside the slice (strings, dicts, keysets, shapes, is/as, isset, braces) |
| `tuple_expression` | handled |  |
| `generic_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `nullable_type_specifier` | handled |  |
| `like_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `attributized_specifier` | rejected | closures, generators, async, attributes and contexts are outside the slice |
| `reified_type_argument` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `type_arguments` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `type_parameters` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `tuple_type_specifier` | handled |  |
| `union_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `intersection_type_specifier` | rejected | types outside the slice (only int, bool, ?int, vec<int>, tuples of these, void) |
| `error` | rejected | a syntax error |
| `list_item` | structural |  |
| `enum_class_label_expression` | rejected | classes, interfaces, traits, enums and their members are outside the slice |
| `module_declaration` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `module_membership_declaration` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `package_expression` | rejected | namespaces, modules, packages, type aliases and file attributes are outside the slice |
| `token` | structural |  |
| `missing` | structural |  |
| `syntax_list` | structural |  |

## Token kinds

Rejected tokens: "token outside the slice" (their constructs are not modelled:
strings beyond an exception message, floats, other integer notations, other
operators, keywords of rejected constructs, XHP).

| Token | Verdict |
|---|---|
| token `Abstract` | rejected |
| token `Arraykey` | rejected |
| token `As` | rejected |
| token `Async` | rejected |
| token `Attribute` | rejected |
| token `Await` | rejected |
| token `Backslash` | handled |
| token `Binary` | rejected |
| token `Bool` | handled |
| token `Boolean` | rejected |
| token `Break` | handled |
| token `Case` | rejected |
| token `Catch` | rejected |
| token `Category` | rejected |
| token `Children` | rejected |
| token `Class` | rejected |
| token `Classname` | rejected |
| token `Clone` | rejected |
| token `Concurrent` | rejected |
| token `Const` | rejected |
| token `Construct` | rejected |
| token `Continue` | handled |
| token `Ctx` | rejected |
| token `Darray` | rejected |
| token `Default` | rejected |
| token `Delay` | rejected |
| token `Dict` | rejected |
| token `Do` | rejected |
| token `Double` | rejected |
| token `Echo` | rejected |
| token `Else` | handled |
| token `Empty` | rejected |
| token `Endif` | rejected |
| token `Enum` | rejected |
| token `Eval` | rejected |
| token `Extends` | rejected |
| token `Fallthrough` | rejected |
| token `Float` | rejected |
| token `File` | rejected |
| token `Final` | rejected |
| token `Finally` | rejected |
| token `For` | handled |
| token `Foreach` | rejected |
| token `Function` | handled |
| token `Global` | rejected |
| token `If` | handled |
| token `Implements` | rejected |
| token `Include` | rejected |
| token `Include_once` | rejected |
| token `Inout` | rejected |
| token `Instanceof` | rejected |
| token `Insteadof` | rejected |
| token `Int` | handled |
| token `Integer` | rejected |
| token `Interface` | rejected |
| token `Is` | rejected |
| token `Isset` | rejected |
| token `Keyset` | rejected |
| token `Lateinit` | rejected |
| token `List` | handled |
| token `Match` | rejected |
| token `Mixed` | rejected |
| token `Module` | rejected |
| token `Named` | rejected |
| token `Nameof` | rejected |
| token `Namespace` | handled |
| token `New` | handled |
| token `Newctx` | rejected |
| token `Newtype` | rejected |
| token `Noreturn` | rejected |
| token `Num` | rejected |
| token `Parent` | rejected |
| token `Print` | rejected |
| token `Private` | rejected |
| token `Protected` | rejected |
| token `Public` | rejected |
| token `Real` | rejected |
| token `Reify` | rejected |
| token `Require` | rejected |
| token `Require_once` | rejected |
| token `Required` | rejected |
| token `Resource` | rejected |
| token `Return` | handled |
| token `Self` | rejected |
| token `Shape` | rejected |
| token `Static` | rejected |
| token `String` | rejected |
| token `Super` | rejected |
| token `Switch` | rejected |
| token `This` | rejected |
| token `Throw` | handled |
| token `Trait` | rejected |
| token `Try` | rejected |
| token `Tuple` | handled |
| token `Type` | rejected |
| token `Unset` | rejected |
| token `Upcast` | rejected |
| token `Use` | handled |
| token `Using` | rejected |
| token `Var` | rejected |
| token `Varray` | rejected |
| token `Vec` | handled |
| token `Void` | handled |
| token `With` | rejected |
| token `Where` | rejected |
| token `While` | handled |
| token `Yield` | rejected |
| token `NullLiteral` | handled |
| token `LeftBracket` | handled |
| token `RightBracket` | handled |
| token `LeftParen` | handled |
| token `RightParen` | handled |
| token `LeftBrace` | handled |
| token `RightBrace` | handled |
| token `Dot` | rejected |
| token `MinusGreaterThan` | rejected |
| token `PlusPlus` | handled |
| token `MinusMinus` | handled |
| token `StarStar` | rejected |
| token `Star` | rejected |
| token `Plus` | handled |
| token `Minus` | handled |
| token `Tilde` | rejected |
| token `Exclamation` | handled |
| token `Dollar` | rejected |
| token `Slash` | rejected |
| token `Percent` | rejected |
| token `LessThanEqualGreaterThan` | rejected |
| token `LessThanLessThan` | rejected |
| token `GreaterThanGreaterThan` | rejected |
| token `LessThan` | handled |
| token `GreaterThan` | handled |
| token `LessThanEqual` | handled |
| token `GreaterThanEqual` | handled |
| token `EqualEqual` | rejected |
| token `EqualEqualEqual` | handled |
| token `ExclamationEqual` | rejected |
| token `ExclamationEqualEqual` | handled |
| token `Carat` | rejected |
| token `Bar` | rejected |
| token `Ampersand` | rejected |
| token `AmpersandAmpersand` | handled |
| token `BarBar` | handled |
| token `Question` | handled |
| token `QuestionAs` | rejected |
| token `QuestionColon` | rejected |
| token `QuestionQuestion` | rejected |
| token `QuestionQuestionEqual` | rejected |
| token `Colon` | handled |
| token `Semicolon` | handled |
| token `Equal` | handled |
| token `StarStarEqual` | rejected |
| token `StarEqual` | rejected |
| token `SlashEqual` | rejected |
| token `PercentEqual` | rejected |
| token `PlusEqual` | handled |
| token `MinusEqual` | handled |
| token `DotEqual` | rejected |
| token `LessThanLessThanEqual` | rejected |
| token `GreaterThanGreaterThanEqual` | rejected |
| token `AmpersandEqual` | rejected |
| token `CaratEqual` | rejected |
| token `BarEqual` | rejected |
| token `Comma` | handled |
| token `At` | rejected |
| token `ColonColon` | rejected |
| token `EqualGreaterThan` | rejected |
| token `EqualEqualGreaterThan` | rejected |
| token `QuestionMinusGreaterThan` | rejected |
| token `DotDotDot` | rejected |
| token `DollarDollar` | rejected |
| token `BarGreaterThan` | rejected |
| token `BarQuestionGreaterThan` | rejected |
| token `SlashGreaterThan` | rejected |
| token `LessThanSlash` | rejected |
| token `LessThanQuestion` | rejected |
| token `Backtick` | rejected |
| token `XHP` | rejected |
| token `Hash` | rejected |
| token `Readonly` | rejected |
| token `Internal` | rejected |
| token `Package` | rejected |
| token `Let` | rejected |
| token `Optional` | rejected |
| token `Absent` | rejected |
| token `ErrorToken` | rejected |
| token `Name` | handled |
| token `Variable` | handled |
| token `DecimalLiteral` | handled |
| token `OctalLiteral` | rejected |
| token `HexadecimalLiteral` | rejected |
| token `BinaryLiteral` | rejected |
| token `FloatingLiteral` | rejected |
| token `SingleQuotedStringLiteral` | handled |
| token `DoubleQuotedStringLiteral` | rejected |
| token `DoubleQuotedStringLiteralHead` | rejected |
| token `StringLiteralBody` | rejected |
| token `DoubleQuotedStringLiteralTail` | rejected |
| token `HeredocStringLiteral` | rejected |
| token `HeredocStringLiteralHead` | rejected |
| token `HeredocStringLiteralTail` | rejected |
| token `NowdocStringLiteral` | rejected |
| token `BooleanLiteral` | handled |
| token `XHPCategoryName` | rejected |
| token `XHPElementName` | rejected |
| token `XHPClassName` | rejected |
| token `XHPStringLiteral` | rejected |
| token `XHPBody` | rejected |
| token `XHPComment` | rejected |
| token `Hashbang` | rejected |
| token `EndOfFile` | handled |

## Trivia kinds

Rejected trivia: `HH_FIXME`/`HH_IGNORE_ERROR` comments (they suppress
typechecker errors the frontend relies on), `FALLTHROUGH`, and parser error
recovery (`ExtraTokenError`).

| Trivia | Verdict |
|---|---|
| trivia `WhiteSpace` | handled |
| trivia `EndOfLine` | handled |
| trivia `DelimitedComment` | handled |
| trivia `SingleLineComment` | handled |
| trivia `FixMe` | rejected |
| trivia `Ignore` | rejected |
| trivia `IgnoreError` | rejected |
| trivia `FallThrough` | rejected |
| trivia `ExtraTokenError` | rejected |
