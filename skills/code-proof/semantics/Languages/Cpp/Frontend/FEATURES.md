# Cpp frontend: the classification of the pinned clang++'s whole AST

Every node kind of clang++ 21.1.0 (the pin, `Languages/Cpp/oracle.toml`) has a
verdict here. The kinds are not chosen by hand: `kinds.py` reads them by program
from the pinned installation's own TableGen headers (`<prefix>/include/clang`),
and `Conformance/features_test.py` checks that the table below is exactly
`python3 Languages/Cpp/Frontend/kinds.py --markdown`, that the frontend dispatches
on exactly the handled kinds, and that every rejection program is rejected for
its reason.

| Category | Source | JSON `"kind"` spelling | Count |
|---|---|---|---|
| stmt | `AST/StmtNodes.inc`: concrete statements and expressions | class name (`IfStmt`, `CallExpr`) | 256 |
| decl | `AST/DeclNodes.inc`: concrete declarations | class name + `Decl` (`FunctionDecl`) | 90 |
| type | `AST/TypeNodes.inc`: concrete types | class name + `Type` (types are read from `qualType` / `desugaredQualType` strings; the kinds only classify) | 59 |
| comment | `AST/CommentNodes.inc` | class name (`FullComment`) | 12 |
| cast | `AST/OperationKinds.def` `CAST_OPERATION` | `"castKind"` | 69 |
| binop, unop | `AST/OperationKinds.def` `BINARY_OPERATION`, `UNARY_OPERATION` | `"opcode"` spelling (`++`: `PostInc`/`PreInc` by `"isPostfix"`) | 33, 14 |
| attr | `Basic/AttrList.inc` (one bulk group) | name + `Attr` | 443 |

Verdicts: **handled** (translated; `cpp2lhl.py` dispatches on exactly these),
**ignored** (no meaning: documentation comments), **rejected** (exit 3 with
`REJECT <reason> (<kind>, line N)`).

A handled kind is accepted only in the shapes `cpp2lhl.py`'s docstring lists; any
other shape of it is a rejection naming the construct. In particular:

- `CXXRecordDecl`: only named, trivial, aggregate `struct` definitions without
  base classes, access specifiers, methods, constructors, destructors, or
  bit-fields; compiler-synthesized implicit trivial special members inside such
  a struct are skipped, and any user-declared member function or special member
  is rejected.
- `CXXConstructExpr`: only implicit trivial copy/move construction of an
  admitted aggregate struct (single argument).
- `CXXOperatorCallExpr`: only statement-level implicit trivial copy/move
  assignment (`operator=`) of an admitted aggregate struct.
- `NamespaceDecl`: only named, non-inline namespaces.
- `LValueReferenceType`: only local lvalue references bound to a static place
  (variable, field, constant-indexed array element, or another local reference)
  and function parameters (`T&` via copy-in/copy-out without aliasing, `const T&`
  by value); reference return types and reference fields are rejected.
- `EnumDecl`, `EnumConstantDecl`, `EnumType`: only enumerations with
  enumerators at namespace scope (scoped or not, named or anonymous; an opaque
  declaration, an empty enum, one in a block or a struct, a `bool` underlying
  type, and constants outside `int`/`unsigned int` without a fixed type are
  rejected). A conversion into an enum without a fixed underlying type is
  admitted only for a constant inside its values.
- `TypedefDecl`, `TypeAliasDecl`: only aliases of integer, `bool`, enum, struct
  and constant-length array types (not of reference, pointer or function types,
  not named like a standard integer type).
- `VarDecl` at namespace scope, or `static` in a block: only `const` /
  `constexpr` objects with constant initializers the frontend folds (no
  `extern`, `thread_local`, `inline`, mutable or dynamically initialized ones).
- `SwitchStmt`, `CaseStmt`, `DefaultStmt`: labels only on the body's top-level
  statements, no init statement; `AttributedStmt` only as `[[fallthrough]];`.
- `CXXForRangeStmt`: only over a declared array bound without a dynamic index
  or a constant object, the loop variable of the element type by value, `const
  T&` or `T&`, no init statement; its implicit `__range`/`__begin`/`__end`
  are replaced by an index loop.
- `CharacterLiteral`: only one plain character or a simple escape, type
  `char`.
- `CXXDefaultArgExpr`: the default argument of a value parameter, translated at
  the call.
- `FunctionTemplateDecl`, `TemplateTypeParmDecl`, `NonTypeTemplateParmDecl`,
  `SubstNonTypeTemplateParmExpr`, `SubstTemplateTypeParmType`: the pattern is
  not translated; each specialization clang instantiated is a function keyed
  by its template arguments (types of the slice, integer, `bool` or named enum
  values; an enum argument is clang's literal of its underlying type cast to
  the enum); variadic templates, template template parameters, explicit
  specializations, `if constexpr`, non-type parameters of an anonymous enum and
  of other types are rejected.
- `ConstantExpr`: its operand (case labels, enumerators).

<!-- generated: kinds.py --markdown -->
| Category | Kind | Verdict | Reason |
|---|---|---|---|
| stmt | `WhileStmt` | handled |  |
| stmt | `LabelStmt` | rejected | goto / label |
| stmt | `VAArgExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `UnaryOperator` | handled |  |
| stmt | `UnaryExprOrTypeTraitExpr` | rejected | sizeof / alignof expression |
| stmt | `TypeTraitExpr` | rejected | C++ construct outside the slice |
| stmt | `SubstNonTypeTemplateParmPackExpr` | rejected | C++ construct outside the slice |
| stmt | `SubstNonTypeTemplateParmExpr` | handled |  |
| stmt | `StringLiteral` | rejected | string literal |
| stmt | `StmtExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `SourceLocExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `SizeOfPackExpr` | rejected | C++ construct outside the slice |
| stmt | `ShuffleVectorExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `SYCLUniqueStableNameExpr` | rejected | SYCL construct |
| stmt | `RequiresExpr` | rejected | C++ construct outside the slice |
| stmt | `RecoveryExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `PseudoObjectExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `PredefinedExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ParenListExpr` | rejected | C++ construct outside the slice |
| stmt | `ParenExpr` | handled |  |
| stmt | `PackIndexingExpr` | rejected | C++ construct outside the slice |
| stmt | `PackExpansionExpr` | rejected | C++ construct outside the slice |
| stmt | `UnresolvedMemberExpr` | rejected | C++ construct outside the slice |
| stmt | `UnresolvedLookupExpr` | rejected | C++ construct outside the slice |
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
| stmt | `MaterializeTemporaryExpr` | rejected | temporary materialization |
| stmt | `MSPropertySubscriptExpr` | rejected | Microsoft extension |
| stmt | `MSPropertyRefExpr` | rejected | Microsoft extension |
| stmt | `LambdaExpr` | rejected | lambda expression |
| stmt | `IntegerLiteral` | handled |  |
| stmt | `InitListExpr` | handled |  |
| stmt | `ImplicitValueInitExpr` | handled |  |
| stmt | `ImaginaryLiteral` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `HLSLOutArgExpr` | rejected | HLSL construct |
| stmt | `GenericSelectionExpr` | rejected | _Generic |
| stmt | `GNUNullExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `FunctionParmPackExpr` | rejected | C++ construct outside the slice |
| stmt | `ExprWithCleanups` | rejected | temporary object with cleanups |
| stmt | `ConstantExpr` | handled |  |
| stmt | `FloatingLiteral` | rejected | floating-point literal |
| stmt | `FixedPointLiteral` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ExtVectorElementExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ExpressionTraitExpr` | rejected | C++ construct outside the slice |
| stmt | `EmbedExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `DesignatedInitUpdateExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `DesignatedInitExpr` | rejected | designated initializer |
| stmt | `DependentScopeDeclRefExpr` | rejected | C++ construct outside the slice |
| stmt | `DependentCoawaitExpr` | rejected | C++ construct outside the slice |
| stmt | `DeclRefExpr` | handled |  |
| stmt | `CoyieldExpr` | rejected | C++ construct outside the slice |
| stmt | `CoawaitExpr` | rejected | C++ construct outside the slice |
| stmt | `ConvertVectorExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ConceptSpecializationExpr` | rejected | C++ construct outside the slice |
| stmt | `CompoundLiteralExpr` | rejected | compound literal |
| stmt | `ChooseExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `CharacterLiteral` | handled |  |
| stmt | `ImplicitCastExpr` | handled |  |
| stmt | `ObjCBridgedCastExpr` | rejected | Objective-C construct |
| stmt | `CXXStaticCastExpr` | handled |  |
| stmt | `CXXReinterpretCastExpr` | rejected | C++ cast outside the slice |
| stmt | `CXXDynamicCastExpr` | rejected | C++ cast outside the slice |
| stmt | `CXXConstCastExpr` | rejected | C++ cast outside the slice |
| stmt | `CXXAddrspaceCastExpr` | rejected | C++ cast outside the slice |
| stmt | `CXXFunctionalCastExpr` | rejected | functional-style cast |
| stmt | `CStyleCastExpr` | handled |  |
| stmt | `BuiltinBitCastExpr` | rejected | C++ construct outside the slice |
| stmt | `CallExpr` | handled |  |
| stmt | `UserDefinedLiteral` | rejected | C++ construct outside the slice |
| stmt | `CXXOperatorCallExpr` | handled |  |
| stmt | `CXXMemberCallExpr` | rejected | member function call |
| stmt | `CUDAKernelCallExpr` | rejected | CUDA construct |
| stmt | `CXXUuidofExpr` | rejected | C++ construct outside the slice |
| stmt | `CXXUnresolvedConstructExpr` | rejected | C++ construct outside the slice |
| stmt | `CXXTypeidExpr` | rejected | C++ construct outside the slice |
| stmt | `CXXThrowExpr` | rejected | C++ exceptions |
| stmt | `CXXThisExpr` | rejected | member function (this) |
| stmt | `CXXStdInitializerListExpr` | rejected | C++ construct outside the slice |
| stmt | `CXXScalarValueInitExpr` | rejected | C++ construct outside the slice |
| stmt | `CXXRewrittenBinaryOperator` | rejected | C++ construct outside the slice |
| stmt | `CXXPseudoDestructorExpr` | rejected | C++ construct outside the slice |
| stmt | `CXXParenListInitExpr` | rejected | C++ construct outside the slice |
| stmt | `CXXNullPtrLiteralExpr` | rejected | nullptr / pointer |
| stmt | `CXXNoexceptExpr` | rejected | C++ construct outside the slice |
| stmt | `CXXNewExpr` | rejected | dynamic allocation (new/delete) |
| stmt | `CXXInheritedCtorInitExpr` | rejected | C++ construct outside the slice |
| stmt | `CXXFoldExpr` | rejected | C++ construct outside the slice |
| stmt | `CXXDependentScopeMemberExpr` | rejected | C++ construct outside the slice |
| stmt | `CXXDeleteExpr` | rejected | dynamic allocation (new/delete) |
| stmt | `CXXDefaultInitExpr` | rejected | default member initializer |
| stmt | `CXXDefaultArgExpr` | handled |  |
| stmt | `CXXConstructExpr` | handled |  |
| stmt | `CXXTemporaryObjectExpr` | rejected | temporary object |
| stmt | `CXXBoolLiteralExpr` | handled |  |
| stmt | `CXXBindTemporaryExpr` | rejected | temporary with destructor |
| stmt | `BlockExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `BinaryOperator` | handled |  |
| stmt | `CompoundAssignOperator` | handled |  |
| stmt | `AtomicExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `AsTypeExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ArrayTypeTraitExpr` | rejected | C++ construct outside the slice |
| stmt | `ArraySubscriptExpr` | handled |  |
| stmt | `ArraySectionExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ArrayInitLoopExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ArrayInitIndexExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `AddrLabelExpr` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `ConditionalOperator` | handled |  |
| stmt | `BinaryConditionalOperator` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `AttributedStmt` | handled |  |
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
| stmt | `GotoStmt` | rejected | goto / label |
| stmt | `ForStmt` | handled |  |
| stmt | `DoStmt` | handled |  |
| stmt | `DeclStmt` | handled |  |
| stmt | `CoroutineBodyStmt` | rejected | C++ construct outside the slice |
| stmt | `CoreturnStmt` | rejected | C++ construct outside the slice |
| stmt | `ContinueStmt` | handled |  |
| stmt | `CompoundStmt` | handled |  |
| stmt | `CapturedStmt` | rejected | GNU, Clang or compiler-internal extension |
| stmt | `CXXTryStmt` | rejected | C++ exceptions |
| stmt | `CXXForRangeStmt` | handled |  |
| stmt | `CXXCatchStmt` | rejected | C++ exceptions |
| stmt | `BreakStmt` | handled |  |
| stmt | `MSAsmStmt` | rejected | Microsoft extension |
| stmt | `GCCAsmStmt` | rejected | GNU, Clang or compiler-internal extension |
| decl | `TranslationUnitDecl` | handled |  |
| decl | `TopLevelStmtDecl` | rejected | C++ declaration outside the slice |
| decl | `RequiresExprBodyDecl` | rejected | concept |
| decl | `OutlinedFunctionDecl` | rejected | C++ declaration outside the slice |
| decl | `LinkageSpecDecl` | rejected | C++ declaration outside the slice |
| decl | `ExternCContextDecl` | rejected | C++ declaration outside the slice |
| decl | `ExportDecl` | rejected | C++ declaration outside the slice |
| decl | `CapturedDecl` | rejected | GNU, Clang or compiler-internal extension |
| decl | `BlockDecl` | rejected | GNU, Clang or compiler-internal extension |
| decl | `StaticAssertDecl` | rejected | static_assert |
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
| decl | `NamespaceDecl` | handled |  |
| decl | `HLSLBufferDecl` | rejected | HLSL construct |
| decl | `OMPDeclareReductionDecl` | rejected | OpenMP construct |
| decl | `OMPDeclareMapperDecl` | rejected | OpenMP construct |
| decl | `UnresolvedUsingValueDecl` | rejected | using declaration or directive |
| decl | `UnnamedGlobalConstantDecl` | rejected | C++ declaration outside the slice |
| decl | `TemplateParamObjectDecl` | rejected | template |
| decl | `MSGuidDecl` | rejected | C++ declaration outside the slice |
| decl | `IndirectFieldDecl` | rejected | GNU, Clang or compiler-internal extension |
| decl | `EnumConstantDecl` | handled |  |
| decl | `FunctionDecl` | handled |  |
| decl | `CXXMethodDecl` | rejected | non-trivial class member |
| decl | `CXXDestructorDecl` | rejected | non-trivial class member |
| decl | `CXXConversionDecl` | rejected | non-trivial class member |
| decl | `CXXConstructorDecl` | rejected | non-trivial class member |
| decl | `CXXDeductionGuideDecl` | rejected | C++ declaration outside the slice |
| decl | `VarDecl` | handled |  |
| decl | `VarTemplateSpecializationDecl` | rejected | template |
| decl | `VarTemplatePartialSpecializationDecl` | rejected | template |
| decl | `ParmVarDecl` | handled |  |
| decl | `OMPCapturedExprDecl` | rejected | OpenMP construct |
| decl | `ImplicitParamDecl` | rejected | GNU, Clang or compiler-internal extension |
| decl | `DecompositionDecl` | rejected | structured binding |
| decl | `NonTypeTemplateParmDecl` | handled |  |
| decl | `MSPropertyDecl` | rejected | C++ declaration outside the slice |
| decl | `FieldDecl` | handled |  |
| decl | `ObjCIvarDecl` | rejected | Objective-C construct |
| decl | `ObjCAtDefsFieldDecl` | rejected | Objective-C construct |
| decl | `BindingDecl` | rejected | structured binding |
| decl | `UsingShadowDecl` | rejected | using declaration or directive |
| decl | `ConstructorUsingShadowDecl` | rejected | using declaration or directive |
| decl | `UsingPackDecl` | rejected | using declaration or directive |
| decl | `UsingDirectiveDecl` | rejected | using declaration or directive |
| decl | `UnresolvedUsingIfExistsDecl` | rejected | using declaration or directive |
| decl | `RecordDecl` | rejected | C++ declaration outside the slice |
| decl | `CXXRecordDecl` | handled |  |
| decl | `ClassTemplateSpecializationDecl` | rejected | template |
| decl | `ClassTemplatePartialSpecializationDecl` | rejected | template |
| decl | `EnumDecl` | handled |  |
| decl | `UnresolvedUsingTypenameDecl` | rejected | using declaration or directive |
| decl | `TypedefDecl` | handled |  |
| decl | `TypeAliasDecl` | handled |  |
| decl | `ObjCTypeParamDecl` | rejected | Objective-C construct |
| decl | `TemplateTypeParmDecl` | handled |  |
| decl | `TemplateTemplateParmDecl` | rejected | template |
| decl | `VarTemplateDecl` | rejected | template |
| decl | `TypeAliasTemplateDecl` | rejected | template |
| decl | `FunctionTemplateDecl` | handled |  |
| decl | `ClassTemplateDecl` | rejected | template |
| decl | `ConceptDecl` | rejected | concept |
| decl | `BuiltinTemplateDecl` | rejected | template |
| decl | `ObjCPropertyDecl` | rejected | Objective-C construct |
| decl | `ObjCCompatibleAliasDecl` | rejected | Objective-C construct |
| decl | `NamespaceAliasDecl` | rejected | using declaration or directive |
| decl | `LabelDecl` | rejected | C++ declaration outside the slice |
| decl | `HLSLRootSignatureDecl` | rejected | HLSL construct |
| decl | `UsingEnumDecl` | rejected | using declaration or directive |
| decl | `UsingDecl` | rejected | using declaration or directive |
| decl | `LifetimeExtendedTemporaryDecl` | rejected | C++ declaration outside the slice |
| decl | `ImportDecl` | rejected | C++ declaration outside the slice |
| decl | `ImplicitConceptSpecializationDecl` | rejected | concept |
| decl | `FriendTemplateDecl` | rejected | friend declaration |
| decl | `FriendDecl` | rejected | friend declaration |
| decl | `FileScopeAsmDecl` | rejected | GNU, Clang or compiler-internal extension |
| decl | `EmptyDecl` | rejected | empty declaration |
| decl | `AccessSpecDecl` | rejected | access specifier |
| type | `AdjustedType` | rejected | pointer type |
| type | `DecayedType` | rejected | pointer type |
| type | `ConstantArrayType` | handled |  |
| type | `ArrayParameterType` | rejected | pointer type |
| type | `DependentSizedArrayType` | rejected | array without a constant length |
| type | `IncompleteArrayType` | rejected | array without a constant length |
| type | `VariableArrayType` | rejected | array without a constant length |
| type | `AtomicType` | rejected | GNU, Clang or extension type |
| type | `AttributedType` | rejected | GNU, Clang or extension type |
| type | `BTFTagAttributedType` | rejected | GNU, Clang or extension type |
| type | `BitIntType` | rejected | GNU, Clang or extension type |
| type | `BlockPointerType` | rejected | pointer type |
| type | `CountAttributedType` | rejected | GNU, Clang or extension type |
| type | `BuiltinType` | handled |  |
| type | `ComplexType` | rejected | GNU, Clang or extension type |
| type | `DecltypeType` | rejected | deduced type (auto/decltype) |
| type | `AutoType` | rejected | deduced type (auto/decltype) |
| type | `DeducedTemplateSpecializationType` | rejected | deduced type (auto/decltype) |
| type | `DependentAddressSpaceType` | rejected | template type |
| type | `DependentBitIntType` | rejected | template type |
| type | `DependentNameType` | rejected | template type |
| type | `DependentSizedExtVectorType` | rejected | template type |
| type | `DependentTemplateSpecializationType` | rejected | template type |
| type | `DependentVectorType` | rejected | template type |
| type | `ElaboratedType` | handled |  |
| type | `FunctionNoProtoType` | rejected | function without a prototype |
| type | `FunctionProtoType` | handled |  |
| type | `HLSLAttributedResourceType` | rejected | HLSL construct |
| type | `HLSLInlineSpirvType` | rejected | HLSL construct |
| type | `InjectedClassNameType` | rejected | template type |
| type | `MacroQualifiedType` | rejected | GNU, Clang or extension type |
| type | `ConstantMatrixType` | rejected | GNU, Clang or extension type |
| type | `DependentSizedMatrixType` | rejected | template type |
| type | `MemberPointerType` | rejected | pointer type |
| type | `ObjCObjectPointerType` | rejected | pointer type |
| type | `ObjCObjectType` | rejected | Objective-C construct |
| type | `ObjCInterfaceType` | rejected | Objective-C construct |
| type | `ObjCTypeParamType` | rejected | Objective-C construct |
| type | `PackExpansionType` | rejected | template type |
| type | `PackIndexingType` | rejected | template type |
| type | `ParenType` | rejected | GNU, Clang or extension type |
| type | `PipeType` | rejected | GNU, Clang or extension type |
| type | `PointerType` | rejected | pointer type |
| type | `LValueReferenceType` | handled |  |
| type | `RValueReferenceType` | rejected | rvalue reference type |
| type | `SubstTemplateTypeParmPackType` | rejected | template type |
| type | `SubstTemplateTypeParmType` | handled |  |
| type | `EnumType` | handled |  |
| type | `RecordType` | handled |  |
| type | `TemplateSpecializationType` | rejected | template type |
| type | `TemplateTypeParmType` | rejected | template type |
| type | `TypeOfExprType` | rejected | GNU, Clang or extension type |
| type | `TypeOfType` | rejected | GNU, Clang or extension type |
| type | `TypedefType` | handled |  |
| type | `UnaryTransformType` | rejected | deduced type (auto/decltype) |
| type | `UnresolvedUsingType` | rejected | template type |
| type | `UsingType` | rejected | template type |
| type | `VectorType` | rejected | GNU, Clang or extension type |
| type | `ExtVectorType` | rejected | GNU, Clang or extension type |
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
| cast | `Dependent` | rejected | C++ conversion outside the slice |
| cast | `BitCast` | rejected | pointer or class conversion |
| cast | `LValueBitCast` | rejected | pointer or class conversion |
| cast | `LValueToRValueBitCast` | rejected | pointer or class conversion |
| cast | `LValueToRValue` | handled |  |
| cast | `NoOp` | handled |  |
| cast | `BaseToDerived` | rejected | pointer or class conversion |
| cast | `DerivedToBase` | rejected | pointer or class conversion |
| cast | `UncheckedDerivedToBase` | rejected | pointer or class conversion |
| cast | `Dynamic` | rejected | pointer or class conversion |
| cast | `ToUnion` | rejected | pointer or class conversion |
| cast | `ArrayToPointerDecay` | handled |  |
| cast | `FunctionToPointerDecay` | handled |  |
| cast | `NullToPointer` | rejected | pointer or class conversion |
| cast | `NullToMemberPointer` | rejected | pointer or class conversion |
| cast | `BaseToDerivedMemberPointer` | rejected | pointer or class conversion |
| cast | `DerivedToBaseMemberPointer` | rejected | pointer or class conversion |
| cast | `MemberPointerToBoolean` | rejected | pointer or class conversion |
| cast | `ReinterpretMemberPointer` | rejected | pointer or class conversion |
| cast | `UserDefinedConversion` | rejected | C++ conversion outside the slice |
| cast | `ConstructorConversion` | rejected | C++ conversion outside the slice |
| cast | `IntegralToPointer` | rejected | pointer or class conversion |
| cast | `PointerToIntegral` | rejected | pointer or class conversion |
| cast | `PointerToBoolean` | rejected | pointer or class conversion |
| cast | `ToVoid` | rejected | cast to void |
| cast | `MatrixCast` | rejected | HLSL or vector conversion |
| cast | `VectorSplat` | rejected | HLSL or vector conversion |
| cast | `IntegralCast` | handled |  |
| cast | `IntegralToBoolean` | handled |  |
| cast | `IntegralToFloating` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FloatingToFixedPoint` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FixedPointToFloating` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FixedPointCast` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FixedPointToIntegral` | rejected | floating-point, fixed-point or complex conversion |
| cast | `IntegralToFixedPoint` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FixedPointToBoolean` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FloatingToIntegral` | rejected | floating-point, fixed-point or complex conversion |
| cast | `FloatingToBoolean` | rejected | floating-point, fixed-point or complex conversion |
| cast | `BooleanToSignedIntegral` | rejected | C++ conversion outside the slice |
| cast | `FloatingCast` | rejected | floating-point, fixed-point or complex conversion |
| cast | `CPointerToObjCPointerCast` | rejected | pointer or class conversion |
| cast | `BlockPointerToObjCPointerCast` | rejected | pointer or class conversion |
| cast | `AnyPointerToBlockPointerCast` | rejected | pointer or class conversion |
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
| cast | `BuiltinFnToFnPtr` | rejected | pointer or class conversion |
| cast | `ZeroToOCLOpaqueType` | rejected | pointer or class conversion |
| cast | `AddressSpaceConversion` | rejected | pointer or class conversion |
| cast | `IntToOCLSampler` | rejected | pointer or class conversion |
| cast | `HLSLVectorTruncation` | rejected | HLSL or vector conversion |
| cast | `HLSLArrayRValue` | rejected | HLSL or vector conversion |
| cast | `HLSLElementwiseCast` | rejected | HLSL or vector conversion |
| cast | `HLSLAggregateSplatCast` | rejected | HLSL or vector conversion |
| binop | `PtrMemD (.*)` | rejected | pointer-to-member operator |
| binop | `PtrMemI (->*)` | rejected | pointer-to-member operator |
| binop | `Mul (*)` | handled |  |
| binop | `Div (/)` | handled |  |
| binop | `Rem (%)` | handled |  |
| binop | `Add (+)` | handled |  |
| binop | `Sub (-)` | handled |  |
| binop | `Shl (<<)` | handled |  |
| binop | `Shr (>>)` | handled |  |
| binop | `Cmp (<=>)` | rejected | three-way comparison operator (<=>) |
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
| binop | `Comma (,)` | rejected | comma operator |
| unop | `PostInc (++)` | handled |  |
| unop | `PostDec (--)` | handled |  |
| unop | `PreInc (++)` | handled |  |
| unop | `PreDec (--)` | handled |  |
| unop | `AddrOf (&)` | rejected | pointer operation (&) |
| unop | `Deref (*)` | rejected | pointer operation (*) |
| unop | `Plus (+)` | handled |  |
| unop | `Minus (-)` | handled |  |
| unop | `Not (~)` | handled |  |
| unop | `LNot (!)` | handled |  |
| unop | `Real (__real)` | rejected | GNU, Clang or extension operator |
| unop | `Imag (__imag)` | rejected | GNU, Clang or extension operator |
| unop | `Extension (__extension__)` | rejected | GNU, Clang or compiler-internal extension |
| unop | `Coawait (co_await)` | rejected | coroutine (co_await) |
| attr | all 443 attributes of `Basic/AttrList.inc` | rejected | attribute |
<!-- end generated -->
