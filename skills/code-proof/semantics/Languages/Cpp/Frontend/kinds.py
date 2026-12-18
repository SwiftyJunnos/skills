# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""The Cpp frontend's classification of the pinned clang++'s whole AST, and the
inventory of that AST read by program from the pinned installation's own
headers (`<prefix>/include/clang`, next to the compiler).

Inventories (`inventory()`), with the JSON `"kind"` spelling of each:

| Category | Source (TableGen output of the pinned clang++) | JSON spelling |
|---|---|---|
| `stmt` | `AST/StmtNodes.inc`, concrete statements and expressions | the class name (`IfStmt`, `CallExpr`) |
| `decl` | `AST/DeclNodes.inc`, concrete declarations | class name + `Decl` (`FunctionDecl`) |
| `type` | `AST/TypeNodes.inc`, concrete types | class name + `Type` (`ConstantArrayType`) |
| `comment` | `AST/CommentNodes.inc`, concrete comment nodes | the class name (`FullComment`) |
| `cast` | `AST/OperationKinds.def`, `CAST_OPERATION` | `"castKind"` of a cast |
| `binop`, `unop` | `AST/OperationKinds.def`, `BINARY_OPERATION`, `UNARY_OPERATION` | `"opcode"`: the spelling (`+=`; `++` is `PostInc` or `PreInc` by `"isPostfix"`) |
| `attr` | `Basic/AttrList.inc` (one bulk group) | attribute name + `Attr` |

Abstract classes (`ABSTRACT_*`) and range markers are not node kinds. Every
kind gets a verdict here: `handled` (the frontend translates it, `cpp2lhl.py`
dispatches on exactly these tables), `ignored` (no meaning: comments), or
`rejected` with a reason (the frontend rejects it naming the reason). Standard
library only."""

from __future__ import annotations

import os
import re
import sys

HANDLED, IGNORED, REJECTED = "handled", "ignored", "rejected"

# --- statements and expressions -------------------------------------------------
STMT_HANDLED = {
    "CompoundStmt", "DeclStmt", "NullStmt", "IfStmt", "WhileStmt", "DoStmt", "ForStmt",
    "ReturnStmt", "BreakStmt", "ContinueStmt",
    "IntegerLiteral", "CXXBoolLiteralExpr", "DeclRefExpr", "ParenExpr",
    "ImplicitCastExpr", "CStyleCastExpr", "CXXStaticCastExpr",
    "UnaryOperator", "BinaryOperator", "CompoundAssignOperator", "ConditionalOperator",
    "CallExpr", "MemberExpr", "ArraySubscriptExpr",
    "InitListExpr", "ImplicitValueInitExpr",
    "CXXConstructExpr", "CXXOperatorCallExpr",
    "CharacterLiteral",
    "ConstantExpr",
    "SwitchStmt", "CaseStmt", "DefaultStmt", "AttributedStmt",
    "CXXForRangeStmt",
    "CXXDefaultArgExpr",
    "SubstNonTypeTemplateParmExpr",
}

STMT_GROUPS = [
    (r"^LambdaExpr$", "lambda expression"),
    (r"^(CXXTryStmt|CXXCatchStmt|CXXThrowExpr)$", "C++ exceptions"),
    (r"^(CXXNewExpr|CXXDeleteExpr)$", "dynamic allocation (new/delete)"),
    (r"^(CXXDynamicCastExpr|CXXReinterpretCastExpr|CXXConstCastExpr|CXXAddrspaceCastExpr)$",
     "C++ cast outside the slice"),
    (r"^CXXFunctionalCastExpr$", "functional-style cast"),
    (r"^CXXNullPtrLiteralExpr$", "nullptr / pointer"),
    (r"^CXXThisExpr$", "member function (this)"),
    (r"^CXXMemberCallExpr$", "member function call"),
    (r"^CXXTemporaryObjectExpr$", "temporary object"),
    (r"^MaterializeTemporaryExpr$", "temporary materialization"),
    (r"^CXXBindTemporaryExpr$", "temporary with destructor"),
    (r"^CXXDefaultInitExpr$", "default member initializer"),
    (r"^(CXX|Concept|Requires|Fold|Pack|SubstNonType|Overload|"
     r"Unresolved|Dependent|UserDefined|ArrayTypeTrait|ExpressionTrait|TypeTrait|SizeOfPack|"
     r"ResolvedUnexpanded|CoroutineBody|Coreturn|Coawait|Coyield|DependentCoawait|BuiltinBitCast|"
     r"FunctionParmPack|ParenListExpr)", "C++ construct outside the slice"),
    (r"^ObjC", "Objective-C construct"),
    (r"^(OMP|OpenMP)", "OpenMP construct"),
    (r"^OpenACC", "OpenACC construct"),
    (r"^(CUDA|Cuda)", "CUDA construct"),
    (r"^HLSL", "HLSL construct"),
    (r"^SYCL", "SYCL construct"),
    (r"^(MS|SEH)", "Microsoft extension"),
    (r"^(GotoStmt|LabelStmt)$", "goto / label"),
    (r"^FloatingLiteral$", "floating-point literal"),
    (r"^StringLiteral$", "string literal"),
    (r"^UnaryExprOrTypeTraitExpr$", "sizeof / alignof expression"),
    (r"^ExprWithCleanups$", "temporary object with cleanups"),
    (r"^GenericSelectionExpr$", "_Generic"),
    (r"^CompoundLiteralExpr$", "compound literal"),
    (r"^DesignatedInitExpr$", "designated initializer"),
    (r"^(StmtExpr|ChooseExpr|GNUNullExpr|AddrLabelExpr|IndirectGotoStmt|BinaryConditionalOperator|"
     r"ConvertVectorExpr|ShuffleVectorExpr|BlockExpr|AsTypeExpr|ExtVectorElementExpr|AtomicExpr|"
     r"VAArgExpr|PredefinedExpr|SourceLocExpr|EmbedExpr|PseudoObjectExpr|"
     r"OpaqueValueExpr|GCCAsmStmt|AsmStmt|ArraySectionExpr|MatrixSubscriptExpr|RecoveryExpr|"
     r"CapturedStmt|ImaginaryLiteral|FixedPointLiteral|AttributedStmt|NoInitExpr|"
     r"DesignatedInitUpdateExpr|ArrayInitLoopExpr|ArrayInitIndexExpr|ConstantExpr|OffsetOfExpr)$",
     "GNU, Clang or compiler-internal extension"),
]

# --- declarations ---------------------------------------------------------------
DECL_HANDLED = {
    "TranslationUnitDecl", "NamespaceDecl", "FunctionDecl", "ParmVarDecl", "VarDecl",
    "CXXRecordDecl", "FieldDecl",
    "TypedefDecl", "TypeAliasDecl",
    "EnumDecl", "EnumConstantDecl",
    "FunctionTemplateDecl", "TemplateTypeParmDecl", "NonTypeTemplateParmDecl",
}

DECL_GROUPS = [
    (r"^(ClassTemplate|FunctionTemplate|VarTemplate|TypeAliasTemplate|Template|BuiltinTemplate|"
     r"NonTypeTemplateParm|TemplateParamObject)", "template"),
    (r"^(CXXConstructor|CXXDestructor|CXXConversion|CXXMethod)Decl$", "non-trivial class member"),
    (r"^AccessSpecDecl$", "access specifier"),
    (r"^Friend", "friend declaration"),
    (r"^(Using|UnresolvedUsing|NamespaceAlias|ConstructorUsingShadow)", "using declaration or directive"),
    (r"^StaticAssertDecl$", "static_assert"),
    (r"^(Decomposition|Binding)Decl$", "structured binding"),
    (r"^(Concept|ImplicitConceptSpecialization|RequiresExprBody)", "concept"),
    (r"^(LinkageSpec|ExternCContext|Export|Import|CXXDeductionGuide|LifetimeExtendedTemporary|"
     r"UnnamedGlobalConstant|MSGuid|MSProperty|Label|TopLevelStmt|OutlinedFunction|Record)Decl$",
     "C++ declaration outside the slice"),
    (r"^ObjC", "Objective-C construct"),
    (r"^OMP", "OpenMP construct"),
    (r"^OpenACC", "OpenACC construct"),
    (r"^HLSL", "HLSL construct"),
    (r"^(Block|Captured|PragmaComment|PragmaDetectMismatch|FileScopeAsm|ImplicitParam|IndirectField)Decl$",
     "GNU, Clang or compiler-internal extension"),
    (r"^EmptyDecl$", "empty declaration"),
]

# --- types ----------------------------------------------------------------------
TYPE_HANDLED = {
    "BuiltinType", "RecordType", "ConstantArrayType", "ElaboratedType", "FunctionProtoType",
    "TypedefType", "LValueReferenceType",
    "EnumType",
    "SubstTemplateTypeParmType",
}

TYPE_GROUPS = [
    (r"^RValueReferenceType$", "rvalue reference type"),
    (r"^(Pointer|Decayed|Adjusted|ArrayParameter|BlockPointer|ObjCObjectPointer|MemberPointer)Type$",
     "pointer type"),
    (r"^(IncompleteArray|VariableArray|DependentSizedArray)Type$", "array without a constant length"),
    (r"^(Auto|DeducedTemplateSpecialization|Decltype|UnaryTransform)Type$", "deduced type (auto/decltype)"),
    (r"^(Dependent\w*|InjectedClassName|PackExpansion|PackIndexing|SubstTemplateTypeParm\w*|"
     r"TemplateSpecialization|TemplateTypeParm|UnresolvedUsing|Using)Type$", "template type"),
    (r"^ObjC\w*Type$", "Objective-C construct"),
    (r"^HLSL\w*Type$", "HLSL construct"),
    (r"^(Vector|ExtVector|ConstantMatrix|Pipe|BitInt|Complex|Atomic|CountAttributed|BTFTagAttributed|"
     r"Attributed|MacroQualified|TypeOf|TypeOfExpr|Paren)Type$", "GNU, Clang or extension type"),
    (r"^FunctionNoProtoType$", "function without a prototype"),
]

# --- casts ----------------------------------------------------------------------
CAST_HANDLED = {
    "LValueToRValue", "IntegralToBoolean", "IntegralCast", "NoOp",
    "ArrayToPointerDecay", "FunctionToPointerDecay",
}

CAST_GROUPS = [
    (r"Floating|Fixed|Complex", "floating-point, fixed-point or complex conversion"),
    (r"Pointer|BitCast|ToUnion|NullTo|Reinterpret|Member|Dynamic|Derived|Base|AddressSpace|"
     r"IntToOCLSampler|ZeroToOCLOpaqueType|BuiltinFnToFnPtr", "pointer or class conversion"),
    (r"^ToVoid$", "cast to void"),
    (r"Atomic", "atomic conversion"),
    (r"ARC|ObjC|Block", "Objective-C construct"),
    (r"HLSL|Matrix|Vector", "HLSL or vector conversion"),
    (r"UserDefined|Constructor|Dependent|BooleanToSignedIntegral|LValueToRValueBitCast",
     "C++ conversion outside the slice"),
]

# --- operators ------------------------------------------------------------------
BINOP_HANDLED = {
    "Mul", "Div", "Rem", "Add", "Sub", "Shl", "Shr",
    "LT", "GT", "LE", "GE", "EQ", "NE",
    "And", "Xor", "Or", "LAnd", "LOr",
    "Assign", "MulAssign", "DivAssign", "RemAssign", "AddAssign", "SubAssign",
    "ShlAssign", "ShrAssign", "AndAssign", "XorAssign", "OrAssign",
}
BINOP_REJECTED = {
    "Comma": "comma operator",
    "PtrMemD": "pointer-to-member operator",
    "PtrMemI": "pointer-to-member operator",
    "Cmp": "three-way comparison operator (<=>)",
}

UNOP_HANDLED = {"PostInc", "PostDec", "PreInc", "PreDec", "Plus", "Minus", "Not", "LNot"}
UNOP_REJECTED = {
    "AddrOf": "pointer operation (&)",
    "Deref": "pointer operation (*)",
    "Real": "GNU, Clang or extension operator",
    "Imag": "GNU, Clang or extension operator",
    "Extension": "GNU, Clang or compiler-internal extension",
    "Coawait": "coroutine (co_await)",
}

ATTR_REASON = "attribute"
COMMENT_REASON = "comment (no meaning)"


def _verdict(kind: str, handled: set[str], groups: list[tuple[str, str]]) -> tuple[str, str]:
    if kind in handled:
        return HANDLED, ""
    for pat, reason in groups:
        if re.search(pat, kind):
            return REJECTED, reason
    return REJECTED, ""   # unclassified: the features test fails on an empty reason


def headers() -> str:
    """The pinned installation's clang headers (`$LEANSEM_CPP_HEADERS` overrides)."""
    import toolchain
    return os.environ.get("LEANSEM_CPP_HEADERS") or toolchain.resource_include()


def _concrete(path: str, suffix: str = "") -> list[str]:
    out = []
    for line in open(path):
        m = re.match(r"^([A-Z_]+)\((\w+)", line)
        if not m:
            continue
        mac = m.group(1)
        if mac.startswith(("ABSTRACT", "LAST_", "LEAF_")) or mac.endswith("_RANGE"):
            continue
        if m.group(2) + suffix not in out:
            out.append(m.group(2) + suffix)
    return out


def inventory(root: str | None = None) -> dict[str, list]:
    """Every node kind of the pinned clang++, by category, read from its headers."""
    root = root or headers()
    ops = open(os.path.join(root, "AST", "OperationKinds.def")).read()
    attrs = re.findall(r"^[A-Z_]*ATTR\((\w+)\)", open(os.path.join(root, "Basic", "AttrList.inc")).read(), re.M)
    return {
        "stmt": _concrete(os.path.join(root, "AST", "StmtNodes.inc")),
        "decl": _concrete(os.path.join(root, "AST", "DeclNodes.inc"), "Decl"),
        "type": _concrete(os.path.join(root, "AST", "TypeNodes.inc"), "Type"),
        "comment": _concrete(os.path.join(root, "AST", "CommentNodes.inc")),
        "cast": re.findall(r"^CAST_OPERATION\((\w+)\)", ops, re.M),
        "binop": re.findall(r'^BINARY_OPERATION\((\w+),\s*"([^"]*)"\)', ops, re.M),
        "unop": re.findall(r'^UNARY_OPERATION\((\w+),\s*"([^"]*)"\)', ops, re.M),
        "attr": sorted({a + "Attr" for a in attrs}),
    }


def classify(category: str, kind: str) -> tuple[str, str]:
    """The verdict and reason of one kind of one category."""
    if category == "stmt":
        return _verdict(kind, STMT_HANDLED, STMT_GROUPS)
    if category == "decl":
        return _verdict(kind, DECL_HANDLED, DECL_GROUPS)
    if category == "type":
        return _verdict(kind, TYPE_HANDLED, TYPE_GROUPS)
    if category == "cast":
        return _verdict(kind, CAST_HANDLED, CAST_GROUPS)
    if category == "binop":
        return (HANDLED, "") if kind in BINOP_HANDLED else (REJECTED, BINOP_REJECTED.get(kind, ""))
    if category == "unop":
        return (HANDLED, "") if kind in UNOP_HANDLED else (REJECTED, UNOP_REJECTED.get(kind, ""))
    if category == "comment":
        return IGNORED, COMMENT_REASON
    if category == "attr":
        return REJECTED, ATTR_REASON
    raise KeyError(category)


def table(root: str | None = None) -> list[tuple[str, str, str, str]]:
    """(category, kind, verdict, reason) for every kind of the pinned clang++;
    operators as `Name (spelling)`."""
    inv = inventory(root)
    rows = []
    for cat in ("stmt", "decl", "type", "comment", "cast", "binop", "unop"):
        for k in inv[cat]:
            name = k[0] if isinstance(k, tuple) else k
            label = f"{k[0]} ({k[1]})" if isinstance(k, tuple) else k
            v, r = classify(cat, name)
            rows.append((cat, label, v, r))
    return rows


def markdown(root: str | None = None) -> str:
    """The generated part of `FEATURES.md` (the features test compares it)."""
    inv = inventory(root)
    out = ["| Category | Kind | Verdict | Reason |", "|---|---|---|---|"]
    for cat, label, v, r in table(root):
        out.append(f"| {cat} | `{label}` | {v} | {r} |")
    out.append(f"| attr | all {len(inv['attr'])} attributes of `Basic/AttrList.inc` | {REJECTED} | {ATTR_REASON} |")
    return "\n".join(out)


if __name__ == "__main__":
    if sys.argv[1:] == ["--markdown"]:
        print(markdown())
    else:
        inv = inventory()
        print({k: len(v) for k, v in inv.items()})
        bad = [(c, k) for c, k, v, r in table() if v == REJECTED and not r]
        print("unclassified:", bad)
