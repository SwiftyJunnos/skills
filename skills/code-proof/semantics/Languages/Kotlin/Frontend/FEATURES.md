# Kotlin frontend: FIR classes

Every `org.jetbrains.kotlin.fir.FirElement` class of the pinned compiler
(`kotlin-compiler.jar` of Kotlin 2.4.21; names below are relative to
`org.jetbrains.kotlin.fir.`), with its verdict in `Frontend/kinds.py`. The list is
obtained by program (`FirDump.kt`'s `main` over the jar) and checked against this
table and `kinds.NODES` by `Conformance/features_test.py`. A node of a class not in
the table is a rejection (`unclassified FIR class`).

Verdicts: **modelled** (translated with its full meaning), **pattern** (only in the
shapes named; any other use is a rejection naming it), **structural** (no
run-time meaning of its own), **rejected** (a rejection naming the group),
**abstract** (an abstract class or interface: never the runtime class of a node).
For rejected classes the third column is the reason the frontend prints.

Totals: 368 classes: 8 modelled, 24 pattern, 13 structural, 154 rejected, 169 abstract.

Calls are classified by FIR's resolved callable id, not by class: a
`FirFunctionCallImpl` of anything outside the list in its row is a rejection
(`function <callable id> (outside the slice)`); so are types outside `Int`,
`Long`, `Boolean`, `Int?`, `Long?`, `List<Long>`, `Pair<A, B>`, `Unit` and the
owned `MutableList<Long>` (`type <type> (outside the slice)`).

| Class | Verdict | Shapes or reason |
|---|---|---|
| `expressions.impl.FirBlockImpl` | modelled | a block: its value is its last expression's |
| `expressions.impl.FirBooleanOperatorExpressionImpl` | modelled | `&&`, `\|\|` (short-circuit) |
| `expressions.impl.FirCheckNotNullCallImpl` | modelled | `!!`: `NullPointerException` on `null` |
| `expressions.impl.FirElseIfTrueCondition` | modelled | the `else` branch's condition |
| `expressions.impl.FirElvisExpressionImpl` | modelled | `?:`: the right side only on `null` |
| `expressions.impl.FirEmptyExpressionBlock` | modelled | an empty block (`Unit`) |
| `expressions.impl.FirRegularWhenBranch` | modelled | a branch: condition and result |
| `expressions.impl.FirSingleExpressionBlock` | modelled | the block of an expression body or branch |
| `declarations.impl.FirFileImpl` | pattern | the file: no package; top-level functions only |
| `declarations.impl.FirNamedFunctionImpl` | pattern | a top-level function: plain name (not `main`, not `lhl*`), no overloads, modifiers, receivers, type or context parameters; slice parameter and return types |
| `declarations.impl.FirPropertyImpl` | pattern | a local `val`/`var` of a slice value type (or an owned `MutableList` `val`, initialised by `mutableListOf`/`toMutableList`); the desugared `<destruct>` and `<unary>` locals |
| `declarations.impl.FirValueParameterImpl` | pattern | no default, vararg, crossinline or noinline; a slice value type |
| `expressions.impl.FirBreakExpressionImpl` | pattern | `break` of the innermost loop, not in a loop condition |
| `expressions.impl.FirComparisonExpressionImpl` | pattern | `< <= > >=` through `Int.compareTo`/`Long.compareTo` |
| `expressions.impl.FirComponentCallImpl` | pattern | `Pair.component1`/`component2` of a destructuring declaration |
| `expressions.impl.FirContinueExpressionImpl` | pattern | `continue` of the innermost loop, not in a loop condition |
| `expressions.impl.FirDesugaredAssignmentValueReferenceExpressionImpl` | pattern | the target of a desugared `+=`/`++`: the local it names |
| `expressions.impl.FirDoWhileLoopImpl` | pattern | `do`-`while` without a label (`continue` goes to the condition) |
| `expressions.impl.FirEqualityOperatorCallImpl` | pattern | `==`/`!=` on two numbers of one type (nullable included), booleans, lists, or with `null`; not `===`/`!==` |
| `expressions.impl.FirFunctionCallImpl` | pattern | by resolved callable id: the file's functions; `Int`/`Long` `plus minus unaryMinus inc dec compareTo toInt toLong`; `Boolean.not`; `minOf`/`maxOf`; `require`/`check`; `Pair`/`to`/`component1`/`component2`; list `get isEmpty subList toList plus listOf emptyList`; owned `MutableList` `add addAll set plusAssign` as statements, `mutableListOf`/`toMutableList` as initialisers |
| `expressions.impl.FirLiteralExpressionImpl` | pattern | decimal `Int`/`Long` literals in range (raw text), `true`, `false`, `null`; strings only as exception messages |
| `expressions.impl.FirPropertyAccessExpressionImpl` | pattern | a local; `size`; `Pair.first`/`second`; `Int`/`Long` `MAX_VALUE`/`MIN_VALUE` |
| `expressions.impl.FirResolvedQualifierImpl` | pattern | a package or companion qualifier of a call or constant (no run-time effect) |
| `expressions.impl.FirReturnExpressionImpl` | pattern | `return` from the enclosing function |
| `expressions.impl.FirSmartCastExpressionImpl` | pattern | stable smart casts from `Int?`/`Long?` to `Int`/`Long` (no conversion) |
| `expressions.impl.FirThrowExpressionImpl` | pattern | `throw C()`/`throw C("...")` for the `java.lang` classes in `kt2lhl.EXCEPTIONS` |
| `expressions.impl.FirUnitExpression` | pattern | the `Unit` after `x[i] = e` |
| `expressions.impl.FirVarargArgumentsExpressionImpl` | pattern | the elements of `listOf(a, b, ...)`/`mutableListOf(a, b, ...)`; no spread |
| `expressions.impl.FirVariableAssignmentImpl` | pattern | assignment to a local `var` (not a `MutableList`); `+=`, `-=`, `++`, `--` desugared |
| `expressions.impl.FirWhenExpressionImpl` | pattern | `if`/`else` and `when` without a subject or guards |
| `expressions.impl.FirWhileLoopImpl` | pattern | `while` without a label |
| `impl.FirPackageDirectiveImpl` | pattern | only the root package |
| `declarations.impl.FirDefaultPropertyBackingField` | structural | no run-time meaning (references, type references, statuses, argument lists) |
| `declarations.impl.FirResolvedDeclarationStatusImpl` | structural | no run-time meaning (references, type references, statuses, argument lists) |
| `declarations.impl.FirResolvedDeclarationStatusWithAlteredDefaults` | structural | no run-time meaning (references, type references, statuses, argument lists) |
| `declarations.impl.FirResolvedDeclarationStatusWithLazyEffectiveVisibility` | structural | no run-time meaning (references, type references, statuses, argument lists) |
| `expressions.FirEmptyArgumentList` | structural | no run-time meaning (references, type references, statuses, argument lists) |
| `expressions.impl.FirArgumentListImpl` | structural | no run-time meaning (references, type references, statuses, argument lists) |
| `expressions.impl.FirResolvedArgumentListImpl` | structural | no run-time meaning (references, type references, statuses, argument lists) |
| `references.impl.FirResolvedNamedReferenceImpl` | structural | no run-time meaning (references, type references, statuses, argument lists) |
| `references.impl.FirStubReference` | structural | no run-time meaning (references, type references, statuses, argument lists) |
| `resolve.dfa.FirControlFlowGraphReferenceImpl` | structural | no run-time meaning (references, type references, statuses, argument lists) |
| `types.impl.FirImplicitUnitTypeRef` | structural | no run-time meaning (references, type references, statuses, argument lists) |
| `types.impl.FirResolvedTypeRefImpl` | structural | no run-time meaning (references, type references, statuses, argument lists) |
| `types.impl.FirTypeProjectionWithVarianceImpl` | structural | no run-time meaning (references, type references, statuses, argument lists) |
| `contracts.impl.FirContractElementDeclarationImpl` | rejected | contracts |
| `contracts.impl.FirEffectDeclarationImpl` | rejected | contracts |
| `contracts.impl.FirErrorContractDescriptionImpl` | rejected | contracts |
| `contracts.impl.FirLazyContractDescriptionImpl` | rejected | contracts |
| `contracts.impl.FirLegacyRawContractDescriptionImpl` | rejected | contracts |
| `contracts.impl.FirRawContractDescriptionImpl` | rejected | contracts |
| `contracts.impl.FirResolvedContractDescriptionImpl` | rejected | contracts |
| `expressions.impl.FirContractCallBlock` | rejected | contracts |
| `declarations.impl.FirAnonymousFunctionImpl` | rejected | lambdas, anonymous functions and callable references |
| `expressions.impl.FirAnonymousFunctionExpressionImpl` | rejected | lambdas, anonymous functions and callable references |
| `expressions.impl.FirCallableReferenceAccessImpl` | rejected | lambdas, anonymous functions and callable references |
| `expressions.impl.FirFunctionTypeConversionExpressionImpl` | rejected | lambdas, anonymous functions and callable references |
| `expressions.impl.FirImplicitInvokeCallImpl` | rejected | lambdas, anonymous functions and callable references |
| `impl.FirFunctionTypeParameterImpl` | rejected | lambdas, anonymous functions and callable references |
| `references.impl.FirResolvedCallableReferenceImpl` | rejected | lambdas, anonymous functions and callable references |
| `resolve.calls.stages.FirFakeArgumentForCallableReference` | rejected | lambdas, anonymous functions and callable references |
| `types.impl.FirFunctionTypeRefImpl` | rejected | lambdas, anonymous functions and callable references |
| `types.impl.FirImplicitKMutableProperty0TypeRef` | rejected | lambdas, anonymous functions and callable references |
| `types.impl.FirImplicitKMutableProperty1TypeRef` | rejected | lambdas, anonymous functions and callable references |
| `types.impl.FirImplicitKMutableProperty2TypeRef` | rejected | lambdas, anonymous functions and callable references |
| `types.impl.FirImplicitKProperty0TypeRef` | rejected | lambdas, anonymous functions and callable references |
| `types.impl.FirImplicitKProperty1TypeRef` | rejected | lambdas, anonymous functions and callable references |
| `types.impl.FirImplicitKProperty2TypeRef` | rejected | lambdas, anonymous functions and callable references |
| `types.impl.FirImplicitKPropertyTypeRef` | rejected | lambdas, anonymous functions and callable references |
| `declarations.impl.FirAnonymousInitializerImpl` | rejected | classes, objects, interfaces, enums and their members |
| `declarations.impl.FirAnonymousObjectImpl` | rejected | classes, objects, interfaces, enums and their members |
| `declarations.impl.FirConstructedClassTypeParameterRefImpl` | rejected | classes, objects, interfaces, enums and their members |
| `declarations.impl.FirConstructorImpl` | rejected | classes, objects, interfaces, enums and their members |
| `declarations.impl.FirEnumEntryImpl` | rejected | classes, objects, interfaces, enums and their members |
| `declarations.impl.FirErrorPrimaryConstructorImpl` | rejected | classes, objects, interfaces, enums and their members |
| `declarations.impl.FirFieldImpl` | rejected | classes, objects, interfaces, enums and their members |
| `declarations.impl.FirOuterClassTypeParameterRefImpl` | rejected | classes, objects, interfaces, enums and their members |
| `declarations.impl.FirPrimaryConstructor` | rejected | classes, objects, interfaces, enums and their members |
| `declarations.impl.FirReceiverParameterImpl` | rejected | classes, objects, interfaces, enums and their members |
| `declarations.impl.FirRegularClassImpl` | rejected | classes, objects, interfaces, enums and their members |
| `expressions.impl.FirAnonymousObjectExpressionImpl` | rejected | classes, objects, interfaces, enums and their members |
| `expressions.impl.FirDelegatedConstructorCallImpl` | rejected | classes, objects, interfaces, enums and their members |
| `expressions.impl.FirEnumEntryDeserializedAccessExpressionImpl` | rejected | classes, objects, interfaces, enums and their members |
| `expressions.impl.FirInaccessibleReceiverExpressionImpl` | rejected | classes, objects, interfaces, enums and their members |
| `expressions.impl.FirLazyDelegatedConstructorCall` | rejected | classes, objects, interfaces, enums and their members |
| `expressions.impl.FirMultiDelegatedConstructorCallImpl` | rejected | classes, objects, interfaces, enums and their members |
| `expressions.impl.FirSuperReceiverExpressionImpl` | rejected | classes, objects, interfaces, enums and their members |
| `expressions.impl.FirThisReceiverExpressionImpl` | rejected | classes, objects, interfaces, enums and their members |
| `references.impl.FirErrorSuperReferenceImpl` | rejected | classes, objects, interfaces, enums and their members |
| `references.impl.FirExplicitSuperReference` | rejected | classes, objects, interfaces, enums and their members |
| `references.impl.FirExplicitThisReference` | rejected | classes, objects, interfaces, enums and their members |
| `references.impl.FirImplicitThisReference` | rejected | classes, objects, interfaces, enums and their members |
| `declarations.impl.FirBackingFieldImpl` | rejected | property accessors, delegation and backing fields |
| `declarations.impl.FirDefaultPropertyGetter` | rejected | property accessors, delegation and backing fields |
| `declarations.impl.FirDefaultPropertySetter` | rejected | property accessors, delegation and backing fields |
| `declarations.impl.FirDefaultSetterValueParameter` | rejected | property accessors, delegation and backing fields |
| `declarations.impl.FirPropertyAccessorImpl` | rejected | property accessors, delegation and backing fields |
| `declarations.synthetic.FirSyntheticProperty` | rejected | property accessors, delegation and backing fields |
| `declarations.synthetic.FirSyntheticPropertyAccessor` | rejected | property accessors, delegation and backing fields |
| `expressions.impl.FirWrappedDelegateExpressionImpl` | rejected | property accessors, delegation and backing fields |
| `references.impl.FirBackingFieldReferenceImpl` | rejected | property accessors, delegation and backing fields |
| `references.impl.FirDelegateFieldReferenceImpl` | rejected | property accessors, delegation and backing fields |
| `references.impl.FirPropertyFromParameterResolvedNamedReference` | rejected | property accessors, delegation and backing fields |
| `references.impl.FirPropertyWithExplicitBackingFieldResolvedNamedReferenceImpl` | rejected | property accessors, delegation and backing fields |
| `declarations.impl.FirCodeFragmentImpl` | rejected | scripts, REPL snippets and code fragments |
| `declarations.impl.FirReplSnippetImpl` | rejected | scripts, REPL snippets and code fragments |
| `declarations.impl.FirScriptImpl` | rejected | scripts, REPL snippets and code fragments |
| `declarations.impl.FirScriptReceiverParameterImpl` | rejected | scripts, REPL snippets and code fragments |
| `expressions.impl.FirReplDeclarationReferenceImpl` | rejected | scripts, REPL snippets and code fragments |
| `expressions.impl.FirReplExpressionReferenceImpl` | rejected | scripts, REPL snippets and code fragments |
| `expressions.impl.FirReplPropertyDelegateImpl` | rejected | scripts, REPL snippets and code fragments |
| `expressions.impl.FirReplPropertyInitializerImpl` | rejected | scripts, REPL snippets and code fragments |
| `declarations.impl.FirDanglingModifierListImpl` | rejected | declaration modifiers outside a resolved status, dangling modifiers |
| `declarations.impl.FirDeclarationStatusImpl` | rejected | declaration modifiers outside a resolved status, dangling modifiers |
| `declarations.impl.FirDeclarationStatusWithAlteredDefaults` | rejected | declaration modifiers outside a resolved status, dangling modifiers |
| `declarations.impl.FirErrorFunctionImpl` | rejected | compiler error nodes (never in a program the compiler accepts) |
| `declarations.impl.FirErrorPropertyImpl` | rejected | compiler error nodes (never in a program the compiler accepts) |
| `expressions.impl.FirErrorExpressionImpl` | rejected | compiler error nodes (never in a program the compiler accepts) |
| `expressions.impl.FirErrorLoopImpl` | rejected | compiler error nodes (never in a program the compiler accepts) |
| `expressions.impl.FirErrorResolvedQualifierImpl` | rejected | compiler error nodes (never in a program the compiler accepts) |
| `expressions.impl.FirQualifiedErrorAccessExpressionImpl` | rejected | compiler error nodes (never in a program the compiler accepts) |
| `expressions.impl.FirResolvedArgumentListForErrorCall` | rejected | compiler error nodes (never in a program the compiler accepts) |
| `references.impl.FirErrorNamedReferenceImpl` | rejected | compiler error nodes (never in a program the compiler accepts) |
| `references.impl.FirResolvedErrorReferenceImpl` | rejected | compiler error nodes (never in a program the compiler accepts) |
| `resolve.calls.candidate.FirErrorReferenceWithCandidate` | rejected | compiler error nodes (never in a program the compiler accepts) |
| `types.impl.FirErrorTypeRefImpl` | rejected | compiler error nodes (never in a program the compiler accepts) |
| `declarations.impl.FirImportImpl` | rejected | imports |
| `declarations.impl.FirResolvedImportImpl` | rejected | imports |
| `declarations.impl.FirTypeAliasImpl` | rejected | type aliases and type parameters |
| `declarations.impl.FirTypeParameterImpl` | rejected | type aliases and type parameters |
| `types.impl.FirDynamicTypeRefImpl` | rejected | type aliases and type parameters |
| `types.impl.FirIntersectionTypeRefImpl` | rejected | type aliases and type parameters |
| `types.impl.FirPlaceholderProjectionImpl` | rejected | type aliases and type parameters |
| `types.impl.FirStarProjectionImpl` | rejected | type aliases and type parameters |
| `expressions.impl.FirAnnotationArgumentMappingImpl` | rejected | annotations |
| `expressions.impl.FirAnnotationCallImpl` | rejected | annotations |
| `expressions.impl.FirAnnotationImpl` | rejected | annotations |
| `expressions.impl.FirEmptyAnnotationArgumentMapping` | rejected | annotations |
| `expressions.impl.FirErrorAnnotationCallImpl` | rejected | annotations |
| `java.JavaAnnotationsMappingKt$buildFirAnnotation$argumentMapping$1` | rejected | annotations |
| `java.declarations.FirJavaExternalAnnotation` | rejected | annotations |
| `types.impl.FirImplicitAnnotationTypeRef` | rejected | annotations |
| `expressions.impl.FirAugmentedAssignmentImpl` | rejected | augmented assignments on indexed or member targets |
| `expressions.impl.FirIncrementDecrementExpressionImpl` | rejected | augmented assignments on indexed or member targets |
| `expressions.impl.FirIndexedAccessAugmentedAssignmentImpl` | rejected | augmented assignments on indexed or member targets |
| `expressions.impl.FirCatchImpl` | rejected | try/catch |
| `expressions.impl.FirTryExpressionImpl` | rejected | try/catch |
| `expressions.impl.FirCheckedSafeCallSubjectImpl` | rejected | safe calls (?.) |
| `expressions.impl.FirSafeCallExpressionImpl` | rejected | safe calls (?.) |
| `expressions.impl.FirClassReferenceExpressionImpl` | rejected | type tests, casts and type operators |
| `expressions.impl.FirGetClassCallImpl` | rejected | type tests, casts and type operators |
| `expressions.impl.FirResolvedReifiedParameterReferenceImpl` | rejected | type tests, casts and type operators |
| `expressions.impl.FirTypeOperatorCallImpl` | rejected | type tests, casts and type operators |
| `expressions.impl.FirCollectionLiteralImpl` | rejected | vararg spread, named-argument wrappers and collection literals |
| `expressions.impl.FirNamedArgumentExpressionImpl` | rejected | vararg spread, named-argument wrappers and collection literals |
| `expressions.impl.FirSpreadArgumentExpressionImpl` | rejected | vararg spread, named-argument wrappers and collection literals |
| `expressions.impl.FirExpressionStub` | rejected | unresolved or lazy nodes (never in a resolved tree) |
| `expressions.impl.FirLazyBlockImpl` | rejected | unresolved or lazy nodes (never in a resolved tree) |
| `expressions.impl.FirLazyExpressionImpl` | rejected | unresolved or lazy nodes (never in a resolved tree) |
| `references.impl.FirSimpleNamedReference` | rejected | unresolved or lazy nodes (never in a resolved tree) |
| `resolve.calls.candidate.FirNamedReferenceWithCandidate` | rejected | unresolved or lazy nodes (never in a resolved tree) |
| `resolve.dfa.cfg.FirStub` | rejected | unresolved or lazy nodes (never in a resolved tree) |
| `types.impl.FirImplicitTypeRefImplWithoutSource` | rejected | unresolved or lazy nodes (never in a resolved tree) |
| `types.impl.FirUserTypeRefImpl` | rejected | unresolved or lazy nodes (never in a resolved tree) |
| `types.impl.ResolvedImplicitTypeRef` | rejected | unresolved or lazy nodes (never in a resolved tree) |
| `types.jvm.FirJavaTypeRef` | rejected | unresolved or lazy nodes (never in a resolved tree) |
| `expressions.impl.FirGuardedWhenBranch` | rejected | when with a subject or guards |
| `expressions.impl.FirWhenSubjectExpressionImpl` | rejected | when with a subject or guards |
| `expressions.impl.FirIntegerLiteralOperatorCallImpl` | rejected | operations on integer literals (compile-time folding) |
| `expressions.impl.FirStringConcatenationCallImpl` | rejected | strings and string templates |
| `types.impl.FirImplicitCharIteratorTypeRef` | rejected | strings and string templates |
| `types.impl.FirImplicitCharSequenceTypeRef` | rejected | strings and string templates |
| `types.impl.FirImplicitCharTypeRef` | rejected | strings and string templates |
| `types.impl.FirImplicitStringTypeRef` | rejected | strings and string templates |
| `impl.FirLabelImpl` | rejected | labels |
| `java.declarations.FirJavaClass` | rejected | Java declarations (the slice has no Java sources) |
| `java.declarations.FirJavaConstructor` | rejected | Java declarations (the slice has no Java sources) |
| `java.declarations.FirJavaField` | rejected | Java declarations (the slice has no Java sources) |
| `java.declarations.FirJavaMethod` | rejected | Java declarations (the slice has no Java sources) |
| `java.declarations.FirJavaTypeParameter` | rejected | Java declarations (the slice has no Java sources) |
| `java.declarations.FirJavaValueParameter` | rejected | Java declarations (the slice has no Java sources) |
| `types.impl.FirImplicitAnyTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitBooleanTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitByteTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitDoubleTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitEnumTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitFloatTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitIntTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitLongTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitNothingTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitNullableAnyTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitNullableNothingTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitNumberTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitShortTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitThrowableTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitUByteTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitUIntTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitULongTypeRef` | rejected | implicit type references of types outside the slice |
| `types.impl.FirImplicitUShortTypeRef` | rejected | implicit type references of types outside the slice |
| `FirAnnotationContainer` | abstract | abstract class or interface (never a node's runtime class) |
| `FirElement` | abstract | abstract class or interface (never a node's runtime class) |
| `FirElementWithResolveState` | abstract | abstract class or interface (never a node's runtime class) |
| `FirFunctionTypeParameter` | abstract | abstract class or interface (never a node's runtime class) |
| `FirLabel` | abstract | abstract class or interface (never a node's runtime class) |
| `FirPackageDirective` | abstract | abstract class or interface (never a node's runtime class) |
| `FirPureAbstractElement` | abstract | abstract class or interface (never a node's runtime class) |
| `FirTargetElement` | abstract | abstract class or interface (never a node's runtime class) |
| `contracts.FirContractDescription` | abstract | abstract class or interface (never a node's runtime class) |
| `contracts.FirContractElementDeclaration` | abstract | abstract class or interface (never a node's runtime class) |
| `contracts.FirEffectDeclaration` | abstract | abstract class or interface (never a node's runtime class) |
| `contracts.FirErrorContractDescription` | abstract | abstract class or interface (never a node's runtime class) |
| `contracts.FirLazyContractDescription` | abstract | abstract class or interface (never a node's runtime class) |
| `contracts.FirLegacyRawContractDescription` | abstract | abstract class or interface (never a node's runtime class) |
| `contracts.FirRawContractDescription` | abstract | abstract class or interface (never a node's runtime class) |
| `contracts.FirResolvedContractDescription` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirAnonymousFunction` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirAnonymousInitializer` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirAnonymousObject` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirBackingField` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirCallableDeclaration` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirClass` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirClassLikeDeclaration` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirCodeFragment` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirConstructedClassTypeParameterRef` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirConstructor` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirContractDescriptionOwner` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirControlFlowGraphOwner` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirDanglingModifierList` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirDeclaration` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirDeclarationStatus` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirEnumEntry` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirErrorFunction` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirErrorPrimaryConstructor` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirErrorProperty` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirField` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirFile` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirFunction` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirImport` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirMemberDeclaration` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirNamedFunction` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirOuterClassTypeParameterRef` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirProperty` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirPropertyAccessor` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirReceiverParameter` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirRegularClass` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirReplSnippet` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirResolvedDeclarationStatus` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirResolvedImport` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirScript` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirScriptReceiverParameter` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirTypeAlias` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirTypeParameter` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirTypeParameterRef` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirTypeParameterRefsOwner` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirTypeParametersOwner` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirValueParameter` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.FirVariable` | abstract | abstract class or interface (never a node's runtime class) |
| `declarations.impl.FirDefaultPropertyAccessor` | abstract | abstract class or interface (never a node's runtime class) |
| `diagnostics.FirDiagnosticHolder` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirAbstractArgumentList` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirAnnotation` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirAnnotationArgumentMapping` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirAnnotationCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirAnonymousFunctionExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirAnonymousObjectExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirArgumentList` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirAugmentedAssignment` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirBlock` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirBooleanOperatorExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirBreakExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirCallableReferenceAccess` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirCatch` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirCheckNotNullCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirCheckedSafeCallSubject` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirClassReferenceExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirCollectionLiteral` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirComparisonExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirComponentCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirContextArgumentListOwner` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirContinueExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirDelegatedConstructorCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirDesugaredAssignmentValueReferenceExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirDoWhileLoop` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirElvisExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirEnumEntryDeserializedAccessExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirEqualityOperatorCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirErrorAnnotationCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirErrorExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirErrorLoop` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirErrorResolvedQualifier` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirFunctionCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirFunctionTypeConversionExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirGetClassCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirImplicitInvokeCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirInaccessibleReceiverExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirIncrementDecrementExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirIndexedAccessAugmentedAssignment` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirIntegerLiteralOperatorCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirJump` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirLazyBlock` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirLazyExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirLiteralExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirLoop` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirLoopJump` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirMultiDelegatedConstructorCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirNamedArgumentExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirPropertyAccessExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirQualifiedAccessExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirQualifiedErrorAccessExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirQualifierWithContextSensitiveAlternative` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirReplDeclarationReference` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirReplExpressionReference` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirReplPropertyDelegate` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirReplPropertyInitializer` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirResolvable` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirResolvedQualifier` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirResolvedReifiedParameterReference` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirReturnExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirSafeCallExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirSmartCastExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirSpreadArgumentExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirStatement` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirStringConcatenationCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirSuperReceiverExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirThisReceiverExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirThrowExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirTryExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirTypeOperatorCall` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirVarargArgumentsExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirVariableAssignment` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirWhenBranch` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirWhenExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirWhenSubjectExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirWhileLoop` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirWrappedArgumentExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirWrappedDelegateExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.FirWrappedExpression` | abstract | abstract class or interface (never a node's runtime class) |
| `expressions.impl.FirResolvedArgumentList` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirBackingFieldReference` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirControlFlowGraphReference` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirDelegateFieldReference` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirErrorNamedReference` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirErrorSuperReference` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirNamedReference` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirNamedReferenceWithCandidateBase` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirPropertyWithExplicitBackingFieldResolvedNamedReference` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirReference` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirResolvedCallableReference` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirResolvedErrorReference` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirResolvedNamedReference` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirSuperReference` | abstract | abstract class or interface (never a node's runtime class) |
| `references.FirThisReference` | abstract | abstract class or interface (never a node's runtime class) |
| `types.FirDynamicTypeRef` | abstract | abstract class or interface (never a node's runtime class) |
| `types.FirErrorTypeRef` | abstract | abstract class or interface (never a node's runtime class) |
| `types.FirFunctionTypeRef` | abstract | abstract class or interface (never a node's runtime class) |
| `types.FirImplicitTypeRef` | abstract | abstract class or interface (never a node's runtime class) |
| `types.FirIntersectionTypeRef` | abstract | abstract class or interface (never a node's runtime class) |
| `types.FirPlaceholderProjection` | abstract | abstract class or interface (never a node's runtime class) |
| `types.FirResolvedTypeRef` | abstract | abstract class or interface (never a node's runtime class) |
| `types.FirStarProjection` | abstract | abstract class or interface (never a node's runtime class) |
| `types.FirTypeProjection` | abstract | abstract class or interface (never a node's runtime class) |
| `types.FirTypeProjectionWithVariance` | abstract | abstract class or interface (never a node's runtime class) |
| `types.FirTypeRef` | abstract | abstract class or interface (never a node's runtime class) |
| `types.FirUnresolvedTypeRef` | abstract | abstract class or interface (never a node's runtime class) |
| `types.FirUserTypeRef` | abstract | abstract class or interface (never a node's runtime class) |
| `types.impl.FirImplicitBuiltinTypeRef` | abstract | abstract class or interface (never a node's runtime class) |
