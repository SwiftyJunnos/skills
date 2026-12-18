// Copyright (c) Meta Platforms, Inc. and affiliates.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// The classification of the whole AST of the pinned toolchain: every SyntaxKind
// (Roslyn 5.9.0, C# 14) and every OperationKind, as `--kinds` lists them by program.
// Verdicts: modelled, structural, pattern, rejected (`../FEATURES.md`). The table is
// enforced on every node, token and trivia of a program (Analyser.CheckKinds) and on
// every IOperation (Analyser.CheckOps); the translation then admits only the stated
// patterns, so a pattern kind outside its form is rejected there.
using System;
using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

static class Table {
  public static readonly Dictionary<string, (string Verdict, string Reason)> Kinds = Build();

  static void Put(Dictionary<string, (string, string)> t, string prefix, string verdict, string reason, params string[] names) {
    foreach (var n in names) {
      if (t.ContainsKey(prefix + n)) throw new InvalidOperationException("classified twice: " + prefix + n);
      t[prefix + n] = (verdict, reason);
    }
  }

  public static IEnumerable<string> SyntaxKinds() =>
    Enum.GetNames<SyntaxKind>().Distinct().Select(n => "syntax:" + n);
  public static IEnumerable<string> OperationKinds() =>
    Enum.GetNames<OperationKind>().Distinct().Select(n => "op:" + n);

  static Dictionary<string, (string, string)> Build() {
    var t = new Dictionary<string, (string, string)>();
    const string S = "syntax:";
    // --- Syntax nodes in the slice.
    Put(t, S, "pattern", "using directives: only `using System;` and `using System.Collections.Generic;`", "UsingDirective");
    Put(t, S, "pattern", "the program: using directives and one static class, no namespace, no top-level statements", "CompilationUnit");
    Put(t, S, "pattern", "one `static class` without base, generics, attributes or partial", "ClassDeclaration");
    Put(t, S, "pattern", "static methods without generics, attributes, overloads or recursion; parameters and result of slice types", "MethodDeclaration");
    Put(t, S, "pattern", "value parameters of slice types (no ref/out/in/params, no default)", "Parameter");
    Put(t, S, "structural", "parameter and argument lists", "ParameterList", "ArgumentList", "BracketedArgumentList", "TypeArgumentList");
    Put(t, S, "pattern", "positional value arguments (no ref/out/in, no names)", "Argument");
    Put(t, S, "modelled", "statements of the slice", "Block", "LocalDeclarationStatement", "VariableDeclaration", "VariableDeclarator",
        "EqualsValueClause", "ExpressionStatement", "IfStatement", "ElseClause", "WhileStatement", "DoStatement", "ForStatement",
        "BreakStatement", "ContinueStatement", "ReturnStatement", "EmptyStatement", "ArrowExpressionClause");
    Put(t, S, "pattern", "`throw new C(\"...\")` with C in ArgumentException, ArgumentOutOfRangeException, InvalidOperationException, Exception and string literal arguments", "ThrowStatement");
    Put(t, S, "pattern", "types: int, long, bool, void, int?, long?, List<long>, value tuples of these", "PredefinedType", "NullableType", "GenericName",
        "TupleType", "TupleElement", "QualifiedName");
    Put(t, S, "modelled", "names resolved by the compiler (locals, parameters, methods of the class, List<long>, Math)", "IdentifierName");
    Put(t, S, "modelled", "expressions of the slice (operators on int, long, bool, int?, long?)", "AddExpression", "SubtractExpression", "MultiplyExpression",
        "LessThanExpression", "LessThanOrEqualExpression", "GreaterThanExpression", "GreaterThanOrEqualExpression", "EqualsExpression",
        "NotEqualsExpression", "LogicalAndExpression", "LogicalOrExpression", "LogicalNotExpression", "UnaryMinusExpression",
        "ConditionalExpression", "CoalesceExpression", "TupleExpression", "TrueLiteralExpression", "FalseLiteralExpression");
    Put(t, S, "structural", "parentheses", "ParenthesizedExpression");
    Put(t, S, "pattern", "integer literals of type int or long (no suffix U, no float, char or decimal literals)", "NumericLiteralExpression");
    Put(t, S, "pattern", "null only as a nullable value type (int?, long?)", "NullLiteralExpression");
    Put(t, S, "pattern", "string literals only as exception messages", "StringLiteralExpression");
    Put(t, S, "pattern", "numeric conversions between int and long (unchecked) and nullable conversions of int?, long?", "CastExpression");
    Put(t, S, "pattern", "member access: List<long>.Count, Nullable.HasValue/.Value, tuple elements, int/long.MinValue/MaxValue, Math.Min/Max, List methods", "SimpleMemberAccessExpression");
    Put(t, S, "pattern", "calls of the class's static methods, Math.Min/Max on int or long, List<long>.GetRange/Add/AddRange", "InvocationExpression");
    Put(t, S, "pattern", "the List<long> indexer", "ElementAccessExpression");
    Put(t, S, "pattern", "new List<long>() (with a collection initializer), and exceptions in throw", "ObjectCreationExpression", "ImplicitObjectCreationExpression");
    Put(t, S, "pattern", "collection initializer of a new List<long>", "CollectionInitializerExpression");
    Put(t, S, "pattern", "assignment as a statement to a local, a parameter or a List<long> element", "SimpleAssignmentExpression");
    Put(t, S, "pattern", "compound assignment as a statement to a local or parameter of type int, long, int?, long?", "AddAssignmentExpression",
        "SubtractAssignmentExpression", "MultiplyAssignmentExpression");
    Put(t, S, "pattern", "++/-- as a statement on a local or parameter of type int or long", "PostIncrementExpression", "PreIncrementExpression",
        "PostDecrementExpression", "PreDecrementExpression");
    Put(t, S, "pattern", "deconstruction of a value tuple into locals and discards", "DeclarationExpression", "ParenthesizedVariableDesignation",
        "SingleVariableDesignation", "DiscardDesignation");
    // --- Syntax nodes outside the slice, by group.
    Put(t, S, "rejected", "other integer and floating-point arithmetic: division and remainder (DivideByZeroException, not modelled), bitwise and shift operators",
        "DivideExpression", "ModuloExpression", "BitwiseAndExpression", "BitwiseOrExpression", "ExclusiveOrExpression", "BitwiseNotExpression",
        "LeftShiftExpression", "RightShiftExpression", "UnsignedRightShiftExpression", "DivideAssignmentExpression", "ModuloAssignmentExpression",
        "AndAssignmentExpression", "OrAssignmentExpression", "ExclusiveOrAssignmentExpression", "LeftShiftAssignmentExpression",
        "RightShiftAssignmentExpression", "UnsignedRightShiftAssignmentExpression", "UnaryPlusExpression", "CoalesceAssignmentExpression");
    Put(t, S, "rejected", "checked and unchecked contexts (overflow checking is not modelled; the default context is unchecked)",
        "CheckedExpression", "UncheckedExpression", "CheckedStatement", "UncheckedStatement");
    Put(t, S, "rejected", "other literals: characters, UTF-8 strings, default", "CharacterLiteralExpression", "Utf8StringLiteralExpression",
        "DefaultLiteralExpression", "DefaultExpression");
    Put(t, S, "rejected", "strings and interpolation", "InterpolatedStringExpression", "InterpolatedStringText", "Interpolation",
        "InterpolationAlignmentClause", "InterpolationFormatClause");
    Put(t, S, "rejected", "pattern matching, switch and type tests", "IsExpression", "AsExpression", "IsPatternExpression", "SwitchStatement",
        "SwitchSection", "CaseSwitchLabel", "CasePatternSwitchLabel", "DefaultSwitchLabel", "SwitchExpression", "SwitchExpressionArm",
        "WhenClause", "ConstantPattern", "DeclarationPattern", "DiscardPattern", "VarPattern", "RecursivePattern", "PositionalPatternClause",
        "PropertyPatternClause", "Subpattern", "ParenthesizedPattern", "RelationalPattern", "TypePattern", "AndPattern", "OrPattern",
        "NotPattern", "ListPattern", "SlicePattern", "ExpressionColon", "GotoCaseStatement", "GotoDefaultStatement");
    Put(t, S, "rejected", "jumps other than break and continue, labels, foreach (collection-modified checks not modelled)", "GotoStatement",
        "LabeledStatement", "ForEachStatement", "ForEachVariableStatement", "YieldReturnStatement", "YieldBreakStatement");
    Put(t, S, "rejected", "exception handling (try/catch/finally) and resource statements", "TryStatement", "CatchClause", "CatchDeclaration",
        "CatchFilterClause", "FinallyClause", "UsingStatement", "LockStatement", "FixedStatement", "ThrowExpression");
    Put(t, S, "rejected", "lambdas, local functions, delegates and closures", "ParenthesizedLambdaExpression", "SimpleLambdaExpression",
        "AnonymousMethodExpression", "LocalFunctionStatement", "DelegateDeclaration");
    Put(t, S, "rejected", "arrays, collection expressions, spreads, ranges and indices from the end", "ArrayCreationExpression",
        "ImplicitArrayCreationExpression", "ArrayInitializerExpression", "ArrayRankSpecifier", "ArrayType", "OmittedArraySizeExpression",
        "CollectionExpression", "ExpressionElement", "SpreadElement", "WithElement", "RangeExpression", "IndexExpression",
        "StackAllocArrayCreationExpression", "ImplicitStackAllocArrayCreationExpression", "ImplicitElementAccess");
    Put(t, S, "rejected", "object and anonymous-object initializers, with-expressions, other object creation", "ObjectInitializerExpression",
        "ComplexElementInitializerExpression", "WithInitializerExpression", "WithExpression", "AnonymousObjectCreationExpression",
        "AnonymousObjectMemberDeclarator", "NameEquals");
    Put(t, S, "rejected", "null-conditional access and the null-forgiving operator (references are never null in the slice)",
        "ConditionalAccessExpression", "MemberBindingExpression", "ElementBindingExpression", "SuppressNullableWarningExpression");
    Put(t, S, "rejected", "named arguments and out variables", "NameColon");
    Put(t, S, "rejected", "unsafe code and pointers", "UnsafeStatement", "UnsafeExpression", "PointerType", "PointerIndirectionExpression",
        "PointerMemberAccessExpression", "AddressOfExpression", "SizeOfExpression", "FunctionPointerType", "FunctionPointerParameter",
        "FunctionPointerParameterList", "FunctionPointerCallingConvention", "FunctionPointerUnmanagedCallingConvention",
        "FunctionPointerUnmanagedCallingConventionList");
    Put(t, S, "rejected", "ref locals, ref returns, ref expressions and __arglist/__makeref", "RefExpression", "RefType", "ScopedType",
        "RefTypeExpression", "RefValueExpression", "MakeRefExpression", "ArgListExpression");
    Put(t, S, "rejected", "async, await, queries (LINQ)", "AwaitExpression", "QueryExpression", "QueryBody", "QueryContinuation", "FromClause",
        "LetClause", "JoinClause", "JoinIntoClause", "WhereClause", "OrderByClause", "AscendingOrdering", "DescendingOrdering", "SelectClause",
        "GroupClause");
    Put(t, S, "rejected", "reflection operators and this/base", "TypeOfExpression", "ThisExpression", "BaseExpression", "FieldExpression");
    Put(t, S, "rejected", "type declarations other than the one static class: structs, records, interfaces, enums, unions, extensions, namespaces",
        "StructDeclaration", "RecordDeclaration", "RecordStructDeclaration", "InterfaceDeclaration", "EnumDeclaration", "EnumMemberDeclaration",
        "UnionDeclaration", "ExtensionBlockDeclaration", "NamespaceDeclaration", "FileScopedNamespaceDeclaration", "ExternAliasDirective",
        "AliasQualifiedName", "BaseList", "SimpleBaseType", "PrimaryConstructorBaseType", "TypeParameterList", "TypeParameter",
        "TypeParameterConstraintClause", "TypeConstraint", "ClassConstraint", "StructConstraint", "ConstructorConstraint",
        "DefaultConstraint", "RefStructConstraint", "AllowsConstraintClause", "OmittedTypeArgument", "ExplicitInterfaceSpecifier",
        "BracketedParameterList", "GlobalStatement", "IncompleteMember");
    Put(t, S, "rejected", "members other than static methods: fields (static state), properties, constructors, operators, events, indexers",
        "FieldDeclaration", "EventFieldDeclaration", "PropertyDeclaration", "EventDeclaration", "IndexerDeclaration", "ConstructorDeclaration",
        "DestructorDeclaration", "OperatorDeclaration", "ConversionOperatorDeclaration", "AccessorList", "GetAccessorDeclaration",
        "SetAccessorDeclaration", "InitAccessorDeclaration", "AddAccessorDeclaration", "RemoveAccessorDeclaration",
        "UnknownAccessorDeclaration", "BaseConstructorInitializer", "ThisConstructorInitializer");
    Put(t, S, "rejected", "attributes (module initializers, nullable and other compiler attributes change meaning)", "AttributeList", "Attribute",
        "AttributeArgumentList", "AttributeArgument", "AttributeTargetSpecifier");
    Put(t, S, "rejected", "preprocessor directives (#if, #define, #nullable, #pragma, #line, ... change what is compiled or checked)",
        "IfDirectiveTrivia", "ElifDirectiveTrivia", "ElseDirectiveTrivia", "EndIfDirectiveTrivia", "RegionDirectiveTrivia",
        "EndRegionDirectiveTrivia", "DefineDirectiveTrivia", "UndefDirectiveTrivia", "ErrorDirectiveTrivia", "WarningDirectiveTrivia",
        "LineDirectiveTrivia", "LineSpanDirectiveTrivia", "LineDirectivePosition", "PragmaWarningDirectiveTrivia",
        "PragmaChecksumDirectiveTrivia", "ReferenceDirectiveTrivia", "LoadDirectiveTrivia", "ShebangDirectiveTrivia",
        "NullableDirectiveTrivia", "IgnoredDirectiveTrivia", "BadDirectiveTrivia", "DisabledTextTrivia", "PreprocessingMessageTrivia",
        "EndOfDirectiveToken");
    Put(t, S, "rejected", "malformed source: skipped tokens, conflict markers, bad tokens", "SkippedTokensTrivia", "ConflictMarkerTrivia", "BadToken");
    Put(t, S, "structural", "whitespace and comments", "WhitespaceTrivia", "EndOfLineTrivia", "SingleLineCommentTrivia", "MultiLineCommentTrivia",
        "DocumentationCommentExteriorTrivia", "SingleLineDocumentationCommentTrivia", "MultiLineDocumentationCommentTrivia",
        "EndOfFileToken", "None", "List");
    var names = Enum.GetNames<SyntaxKind>().Distinct();
    foreach (var n in names) {
      if (t.ContainsKey(S + n)) continue;
      if (n.StartsWith("Xml") || n.EndsWith("Cref") || n.StartsWith("Cref") || n == "EndOfDocumentationCommentToken")
        Put(t, S, "structural", "documentation comments (no meaning)", n);
      else if (n.EndsWith("Keyword") || n.EndsWith("Token"))
        Put(t, S, "structural", "a token: the node that contains it is classified", n);
    }
    // --- Operations (Microsoft.CodeAnalysis.OperationKind).
    const string O = "op:";
    Put(t, O, "structural", "a method body", "MethodBody", "MethodBodyOperation");
    Put(t, O, "modelled", "statements of the slice", "Block", "VariableDeclarationGroup", "VariableDeclaration", "VariableDeclarator",
        "VariableInitializer", "ExpressionStatement", "Conditional", "Loop", "Branch", "Return", "Empty", "Throw");
    Put(t, O, "modelled", "expressions of the slice", "Literal", "LocalReference", "ParameterReference", "Binary", "Unary", "Conversion", "Coalesce",
        "Tuple", "Argument", "SimpleAssignment", "CompoundAssignment", "Increment", "Decrement", "DeconstructionAssignment",
        "DeclarationExpression", "Discard");
    Put(t, O, "pattern", "List<long>.Count/indexer, Nullable.HasValue/Value", "PropertyReference");
    Put(t, O, "pattern", "tuple elements and int/long.MinValue/MaxValue", "FieldReference");
    Put(t, O, "pattern", "the class's static methods, Math.Min/Max, List<long>.GetRange/Add/AddRange", "Invocation");
    Put(t, O, "pattern", "new List<long>() with an optional collection initializer; exceptions in throw", "ObjectCreation", "ObjectOrCollectionInitializer",
        "InstanceReference");
    Put(t, O, "rejected", "outside the slice (see the syntax groups: exception handling, patterns, lambdas, arrays, strings, LINQ, unsafe code, dynamic, ...)",
        Enum.GetNames<OperationKind>().Distinct().Where(n => !t.ContainsKey(O + n)).ToArray());
    return t;
  }
}
