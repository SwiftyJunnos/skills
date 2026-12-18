#!/usr/bin/env python3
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

"""Translate a TypeScript file's functions into the Lean JavaScript slice
(`Languages/JavaScript/Semantics/Syntax.lean`): TypeScript is JavaScript after type
erasure, and the slice reuses the JavaScript semantics.

    ts2lhl.py --src FILE.ts --module NS > out.lean

Steps, each a rejection (exit 3, one line `REJECT <reason>`) when it fails:

0. Brackets nested at most MAX_BRACKETS deep in the text, and the parse tree
   (pinned API, no checking) at most MAX_NESTING deep: tsc's checking time is
   superlinear in nesting (array literals, ?: chains).
1. Compile first: the pinned tsc 7.0.2 (`oracle.toml`, sha256-checked) must accept
   the file in the controlled project (`tsproject.py`: `tsc -p tsconfig.json
   --noEmit`, exit 0; strict, lib es2022 only, noUncheckedIndexedAccess).
2. TypeScript-level checks, on the typed tree of the pinned typed API
   (`ts_dump.mjs`, `typescript/unstable/sync`): no comment directive (`@ts-ignore`,
   `@ts-expect-error`, `@ts-nocheck`, triple-slash references); every node's
   SyntaxKind is classified in `KINDS` (and `FEATURES.md`) and none is rejected;
   no definite-assignment `!`, no overload signature, no `this` parameter; no
   value whose type contains `any` (explicit or implicit); every parameter's type
   lies inside the slice's kinds (undefined, null, boolean, number, arrays and
   tuples), which bound the function's signature.
3. tsc emits the JavaScript (ES2022, CommonJS, noEmitOnError): the program the
   oracle runs. It goes through the JavaScript frontend unchanged
   (`Languages/JavaScript/Frontend/js2lhl.py`: `node --check`, Acorn, its node,
   operator and declaration tables, names, literals checked on their raw text,
   recursion and the stack-weight bound, the static kind checker), except that a
   function's signature is its parameters' TypeScript kinds (step 2), against
   which the kind checker checks the body, instead of one inferred from uses. Its rejections are reported as `emitted JavaScript:
   <reason>`.

Standard library only, plus the pinned tsc, TypeScript package, Node and Acorn.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tsproject  # noqa: E402
JS_FRONTEND = os.path.join(HERE, "..", "..", "JavaScript", "Frontend")
sys.path.insert(0, JS_FRONTEND)
import js2lhl  # noqa: E402
import jstypes  # noqa: E402
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "Core", "Frontend"))
import lean_module  # noqa: E402

JS, ERASED, STRUCTURAL, REJECTED = "js", "erased", "structural", "rejected"
NOT_A_NODE = "keyword or token: part of its parent's syntax, never a node of its own"


def _kinds() -> dict[str, tuple[str, str]]:
    """Every SyntaxKind of the pinned TypeScript 7.0.2, by its first name (aliases
    such as FirstToken share a value): (verdict, reason or note)."""
    k: dict[str, tuple[str, str]] = {}

    def put(verdict: str, why: str, names: str) -> None:
        for n in names.split():
            assert n not in k, n
            k[n] = (verdict, why)

    put(REJECTED, "unknown syntax", "Unknown")
    put(STRUCTURAL, "end of the file", "EndOfFile")
    put(STRUCTURAL, "trivia (comments, whitespace): not nodes; comment directives are checked on the text",
        "SingleLineCommentTrivia MultiLineCommentTrivia NewLineTrivia WhitespaceTrivia "
        "ConflictMarkerTrivia NonTextFileMarkerTrivia")
    put(JS, "a literal: classified by js2lhl on the emitted JavaScript (numbers on their raw text)",
        "NumericLiteral BigIntLiteral StringLiteral RegularExpressionLiteral "
        "NoSubstitutionTemplateLiteral TemplateHead TemplateMiddle TemplateTail")
    put(REJECTED, "JSX", "JsxText JsxTextAllWhiteSpaces")
    put(STRUCTURAL, "punctuation and operator tokens: operators are classified by js2lhl on the emitted "
        "JavaScript; the TypeScript-only uses (definite assignment `!`) are checked on their parent",
        "OpenBraceToken CloseBraceToken OpenParenToken CloseParenToken OpenBracketToken CloseBracketToken "
        "DotToken DotDotDotToken SemicolonToken CommaToken QuestionDotToken LessThanToken LessThanSlashToken "
        "GreaterThanToken LessThanEqualsToken GreaterThanEqualsToken EqualsEqualsToken ExclamationEqualsToken "
        "EqualsEqualsEqualsToken ExclamationEqualsEqualsToken EqualsGreaterThanToken PlusToken MinusToken "
        "AsteriskToken AsteriskAsteriskToken SlashToken PercentToken PlusPlusToken MinusMinusToken "
        "LessThanLessThanToken GreaterThanGreaterThanToken GreaterThanGreaterThanGreaterThanToken "
        "AmpersandToken BarToken CaretToken ExclamationToken TildeToken AmpersandAmpersandToken BarBarToken "
        "QuestionToken ColonToken AtToken QuestionQuestionToken BacktickToken HashToken EqualsToken "
        "PlusEqualsToken MinusEqualsToken AsteriskEqualsToken AsteriskAsteriskEqualsToken SlashEqualsToken "
        "PercentEqualsToken LessThanLessThanEqualsToken GreaterThanGreaterThanEqualsToken "
        "GreaterThanGreaterThanGreaterThanEqualsToken AmpersandEqualsToken BarEqualsToken "
        "BarBarEqualsToken AmpersandAmpersandEqualsToken QuestionQuestionEqualsToken CaretEqualsToken")
    put(JS, "a name: resolved by js2lhl on the emitted JavaScript (type names are erased)", "Identifier")
    put(REJECTED, "classes (private names)", "PrivateIdentifier")
    put(STRUCTURAL, "JSDoc text: a comment, no meaning in a .ts file", "JSDocCommentTextToken")
    put(JS, "a value keyword: classified by js2lhl on the emitted JavaScript",
        "NullKeyword TrueKeyword FalseKeyword ThisKeyword SuperKeyword ImportKeyword")
    put(ERASED, "a type keyword inside the slice's types, erased by tsc",
        "NumberKeyword BooleanKeyword UndefinedKeyword VoidKeyword")
    put(REJECTED, "any", "AnyKeyword")
    put(REJECTED, "unknown (needs typeof narrowing)", "UnknownKeyword")
    put(REJECTED, "never", "NeverKeyword")
    put(REJECTED, "strings", "StringKeyword")
    put(REJECTED, "objects", "ObjectKeyword")
    put(REJECTED, "symbols", "SymbolKeyword UniqueKeyword")
    put(REJECTED, "BigInt", "BigIntKeyword")
    put(REJECTED, "intrinsic types", "IntrinsicKeyword")
    put(REJECTED, "modules (export)", "ExportKeyword DefaultKeyword")
    put(REJECTED, "declare", "DeclareKeyword")
    put(REJECTED, "async functions", "AsyncKeyword AwaitKeyword")
    put(REJECTED, "const enums", "ConstKeyword")
    put(REJECTED, "classes (modifiers)",
        "PublicKeyword PrivateKeyword ProtectedKeyword StaticKeyword ReadonlyKeyword AbstractKeyword "
        "OverrideKeyword AccessorKeyword")
    put(REJECTED, "in and out (variance annotations, the in operator)", "InKeyword OutKeyword")
    put(REJECTED, "type predicates", "AssertsKeyword")
    put(STRUCTURAL, NOT_A_NODE,
        "BreakKeyword CaseKeyword CatchKeyword ClassKeyword ContinueKeyword DebuggerKeyword DeleteKeyword "
        "DoKeyword ElseKeyword EnumKeyword ExtendsKeyword FinallyKeyword ForKeyword FunctionKeyword IfKeyword "
        "InstanceOfKeyword NewKeyword ReturnKeyword SwitchKeyword ThrowKeyword TryKeyword TypeOfKeyword "
        "VarKeyword WhileKeyword WithKeyword ImplementsKeyword InterfaceKeyword LetKeyword PackageKeyword "
        "YieldKeyword AsKeyword AssertKeyword ConstructorKeyword GetKeyword ImmediateKeyword InferKeyword "
        "IsKeyword KeyOfKeyword ModuleKeyword NamespaceKeyword RequireKeyword SatisfiesKeyword SetKeyword "
        "TypeKeyword UsingKeyword FromKeyword GlobalKeyword OfKeyword DeferKeyword")
    put(REJECTED, "namespaces (qualified names)", "QualifiedName")
    put(REJECTED, "computed property names (objects, classes)", "ComputedPropertyName")
    put(REJECTED, "generics", "TypeParameter")
    put(JS, "a parameter: emitted without its type; `this` parameters are rejected", "Parameter")
    put(REJECTED, "decorators", "Decorator")
    put(REJECTED, "interfaces and object types",
        "PropertySignature MethodSignature CallSignature ConstructSignature IndexSignature TypeLiteral")
    put(REJECTED, "classes",
        "PropertyDeclaration MethodDeclaration ClassStaticBlockDeclaration Constructor GetAccessor "
        "SetAccessor SemicolonClassElement ClassDeclaration ClassExpression HeritageClause")
    put(REJECTED, "type predicates", "TypePredicate")
    put(REJECTED, "function types", "FunctionType ConstructorType")
    put(REJECTED, "typeof types", "TypeQuery")
    put(ERASED, "a type: erased by tsc (the parameter kinds it gives bound the signature)",
        "TypeReference ArrayType TupleType UnionType ParenthesizedType LiteralType NamedTupleMember")
    put(REJECTED, "optional and rest tuple elements", "OptionalType RestType")
    put(REJECTED, "intersection types", "IntersectionType")
    put(REJECTED, "conditional types", "ConditionalType InferType")
    put(REJECTED, "this types", "ThisType")
    put(REJECTED, "type operators (keyof, readonly, unique)", "TypeOperator")
    put(REJECTED, "indexed access types", "IndexedAccessType")
    put(REJECTED, "mapped types", "MappedType")
    put(REJECTED, "template literal types", "TemplateLiteralType TemplateLiteralTypeSpan")
    put(REJECTED, "modules (import types)", "ImportType")
    put(REJECTED, "object destructuring", "ObjectBindingPattern")
    put(JS, "classified by js2lhl on the emitted JavaScript",
        "ArrayBindingPattern BindingElement ArrayLiteralExpression PropertyAccessExpression "
        "ElementAccessExpression CallExpression NewExpression TaggedTemplateExpression ParenthesizedExpression "
        "FunctionExpression ArrowFunction DeleteExpression TypeOfExpression VoidExpression AwaitExpression "
        "PrefixUnaryExpression PostfixUnaryExpression BinaryExpression ConditionalExpression "
        "TemplateExpression YieldExpression SpreadElement OmittedExpression MetaProperty TemplateSpan "
        "Block EmptyStatement VariableStatement ExpressionStatement IfStatement DoStatement WhileStatement "
        "ForStatement ForInStatement ForOfStatement ContinueStatement BreakStatement ReturnStatement "
        "WithStatement SwitchStatement LabeledStatement ThrowStatement TryStatement DebuggerStatement "
        "VariableDeclaration VariableDeclarationList FunctionDeclaration CaseBlock CaseClause DefaultClause "
        "CatchClause")
    put(REJECTED, "objects",
        "ObjectLiteralExpression PropertyAssignment ShorthandPropertyAssignment SpreadAssignment")
    put(REJECTED, "type assertions (<T>e)", "TypeAssertionExpression")
    put(REJECTED, "instantiation expressions", "ExpressionWithTypeArguments")
    put(REJECTED, "as (type assertions)", "AsExpression")
    put(REJECTED, "non-null assertions (!)", "NonNullExpression")
    put(REJECTED, "satisfies", "SatisfiesExpression")
    put(ERASED, "a type alias: erased by tsc", "TypeAliasDeclaration")
    put(REJECTED, "interfaces", "InterfaceDeclaration")
    put(REJECTED, "enums", "EnumDeclaration EnumMember")
    put(REJECTED, "namespaces", "ModuleDeclaration ModuleBlock NamespaceExportDeclaration")
    put(REJECTED, "modules (import)",
        "ImportEqualsDeclaration ImportDeclaration ImportClause NamespaceImport NamedImports ImportSpecifier "
        "ExternalModuleReference ImportAttributes ImportAttribute")
    put(REJECTED, "modules (export)", "ExportAssignment ExportDeclaration NamedExports NamespaceExport ExportSpecifier")
    put(REJECTED, "a declaration tsc could not parse", "MissingDeclaration")
    put(REJECTED, "JSX",
        "JsxElement JsxSelfClosingElement JsxOpeningElement JsxClosingElement JsxFragment JsxOpeningFragment "
        "JsxClosingFragment JsxAttribute JsxAttributes JsxSpreadAttribute JsxExpression JsxNamespacedName")
    put(STRUCTURAL, "the file", "SourceFile")
    put(STRUCTURAL, "JSDoc: a comment, no meaning in a .ts file",
        "JSDocTypeExpression JSDocNameReference JSDocAllType JSDocNullableType JSDocNonNullableType "
        "JSDocOptionalType JSDocVariadicType JSDoc JSDocText JSDocTypeLiteral JSDocSignature JSDocLink "
        "JSDocLinkCode JSDocLinkPlain JSDocUnknownTag JSDocAugmentsTag JSDocImplementsTag JSDocDeprecatedTag "
        "JSDocPublicTag JSDocPrivateTag JSDocProtectedTag JSDocReadonlyTag JSDocOverrideTag JSDocCallbackTag "
        "JSDocOverloadTag JSDocParameterTag JSDocReturnTag JSDocThisTag JSDocTypeTag JSDocTemplateTag "
        "JSDocTypedefTag JSDocSeeTag JSDocPropertyTag JSDocThrowsTag JSDocSatisfiesTag JSDocImportTag")
    put(REJECTED, "compiler-internal node (not produced by parsing a .ts file)",
        "SyntheticExpression SyntaxList JSTypeAliasDeclaration JSImportDeclaration NotEmittedStatement "
        "PartiallyEmittedExpression SyntheticReferenceExpression NotEmittedTypeElement")
    put(STRUCTURAL, "the enum's bound, not a kind", "Count")
    return k


KINDS = _kinds()

# Comment directives change what tsc checks or which libraries it loads
# (`@ts-ignore`, `@ts-expect-error`, `@ts-nocheck`, `@ts-check`; `/// <reference
# lib="dom" />`, which tsc honours after a BOM or a block comment too). Matched
# anywhere in the text, case-insensitively, string literals included
# (conservative).
DIRECTIVE = re.compile(r"@ts-[a-z-]+|///", re.I)
# Identifiers: ASCII letters, digits and `_`, written as they read. A non-ASCII,
# escaped (`\u0061`) or `$` name is rejected: it would have to agree across tsc's
# emit, Acorn, the oracle's export line, the drivers' case regex (`[\w.]+`: a
# case naming `$f` would be skipped silently), and Lean string literals.
ASCII_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
# The deepest TypeScript tree translated (js2lhl bounds the emitted ESTree too).
MAX_NESTING = 200
# The most functions translated: the shared emitter's lookup lemmas
# (`Core/Frontend/lean_module.py`, `rfl` against every earlier name) make Lean's
# elaboration quadratic in the count (measured: 100 one-line functions 9.7 s,
# 200 31 s, 400 117 s, 800 over the drivers' 300 s timeout).
MAX_FUNCS = 100
# Emitted before the translated definitions, so no accepted program (nested up to
# MAX_NESTING) fails elaboration on Lean's recursion depth.
MAX_REC_DEPTH = "set_option maxRecDepth 100000"
# The deepest bracket nesting ((, [, {) in the source text, checked before tsc
# runs: tsc's type checking is superlinear in the nesting of array literals
# (measured on the pinned tsc: depth 64 and 100 take 0.03 s, 120 0.8 s, 150 1.5 s,
# 2000 63 minutes). Counted on the raw text, comments and strings included
# (conservative).
MAX_BRACKETS = 64


class Reject(Exception):
    pass


def check_brackets(src: str) -> None:
    depth = 0
    for i, c in enumerate(src):
        if c in "([{":
            depth += 1
            if depth > MAX_BRACKETS:
                raise Reject(f"line {src.count(chr(10), 0, i) + 1}: brackets nested deeper than {MAX_BRACKETS} "
                             "(tsc's checking time grows superlinearly with literal nesting)")
        elif c in ")]}":
            depth = max(0, depth - 1)


def dump(d: str, *mode: str) -> dict:
    node = js2lhl.node_bin()
    r = subprocess.run([node, os.path.join(HERE, "ts_dump.mjs"), tsproject.TS_DIR, tsproject.tsc_bin(), d,
                        str(MAX_NESTING), *mode],
                       capture_output=True, text=True, env=tsproject.tsc_env() | {"NODE_OPTIONS": ""}, cwd=d,
                       timeout=tsproject.TSC_TIMEOUT)
    if r.returncode == 2 or r.returncode < 0:
        # A setup error, or killed by a signal (memory guard, OOM): about the
        # machine, not the program; an error, never a (cached) rejection.
        raise RuntimeError(f"ts_dump failed (exit {r.returncode}): {r.stderr[-2000:]}")
    if r.returncode != 0:
        # The native API server failed on this program (a panic in the pinned
        # tsc's typed API, deterministic for the program): outside what the
        # frontend can type, so a rejection naming the failure, never a crash.
        why = next((x.strip() for x in r.stderr.splitlines() if "panic:" in x or "Error:" in x),
                   r.stderr.strip().splitlines()[-1] if r.stderr.strip() else f"exit {r.returncode}")
        raise Reject(f"the pinned TypeScript typed API failed on this program ({why[:200]})")
    return json.loads(r.stdout)


def check_ts(src: str, tree: dict) -> dict[str, list]:
    """The TypeScript-level checks (step 2); returns each function's parameter
    kinds."""
    m = DIRECTIVE.search(src)
    if m:
        line = src.count("\n", 0, m.start()) + 1
        # Named without its sigil, so a rejection program's header can quote the
        # reason without being a directive itself.
        what = "triple-slash" if m.group(0) == "///" else m.group(0)[1:].lower()
        raise Reject(f"line {line}: TypeScript comment directive {what} "
                     "(ts-ignore, ts-expect-error, ts-nocheck, triple-slash references)")
    if "deep" in tree:
        raise Reject(f"line {tree['deep']}: syntax nested deeper than {MAX_NESTING} nodes")
    if "emptyTuple" in tree:
        raise Reject(f"line {tree['emptyTuple']}: empty tuple types [] (the pinned typed API cannot type their values)")
    if tree["diagnostics"]:
        raise Reject(f"the typed API reports {tree['diagnostics']} diagnostics")
    names = {int(v): n for v, n in tree["kinds"].items()}
    if set(names.values()) != set(KINDS):
        raise RuntimeError("the pinned SyntaxKind enum differs from KINDS (features_test.py)")
    nodes = tree["nodes"]
    # Every rejected construct is named (the first with its line), so a
    # construct nested in another rejected one (a decorator on a class) is seen.
    rejected: list[tuple[int, str]] = []
    for n in nodes:
        name = names.get(n["k"])
        if name is None:
            raise Reject(f"line {n['line']}: unclassified SyntaxKind {n['k']}")
        verdict, why = KINDS[name]
        if verdict == REJECTED and f"{why} ({name})" not in [r for _, r in rejected]:
            rejected.append((n["line"], f"{why} ({name})"))
        if n["d"] > MAX_NESTING:
            raise Reject(f"line {n['line']}: syntax nested deeper than {MAX_NESTING} nodes")
    if rejected:
        also = "; ".join(r for _, r in rejected[1:])
        raise Reject(f"line {rejected[0][0]}: {rejected[0][1]}" + (f" (also: {also})" if also else ""))
    # The forms checked on a node of an accepted kind, after every kind was
    # checked (so a rejected modifier such as `declare` names itself).
    for n in nodes:
        name = names[n["k"]]
        if name == "VariableDeclaration" and n.get("excl"):
            raise Reject(f"line {n['line']}: definite assignment assertions (!)")
        if name == "FunctionDeclaration" and not n.get("body"):
            raise Reject(f"line {n['line']}: overload signatures (a function declaration without a body)")
        if name in ("CallExpression", "NewExpression") and n.get("targs"):
            raise Reject(f"line {n['line']}: explicit type arguments")
    for n in nodes:
        if names[n["k"]] == "Identifier" and not (ASCII_NAME.fullmatch(n["text"]) and n["raw"] == n["text"]):
            raise Reject(f"line {n['line']}: identifier {n['raw'][:40]!r}: only ASCII letters, digits and _ "
                         "written without escapes (non-ASCII, escaped and $ names are not supported end to end)")
    for n in nodes:
        if names[n["k"]] == "Identifier" and n.get("text") == "this" and names[nodes[n["p"]]["k"]] == "Parameter":
            raise Reject(f"line {n['line']}: this parameters")
    if tree["anys"]:
        n = nodes[tree["anys"][0]]
        raise Reject(f"line {n['line']}: a value of a type containing any ({names[n['k']]})")
    sigs: dict[str, list] = {}
    for f, ps in tree["params"]:
        if f in sigs:
            raise Reject(f"function {f} declared twice")
        for i, ks in enumerate(ps):
            if isinstance(ks, str):
                raise Reject(f"parameter {i + 1} of {f} has type {ks[1:]}, outside the slice's types")
        sigs[f] = [frozenset(ks) for ks in ps]
    return sigs


class Typer(jstypes.Typer):
    """The JavaScript kind checker, with narrowing also through `&&` and `||` in a
    condition (`if (a === null || b === null) return ...;` leaves both numbers),
    as tsc narrows. Sound by the truth tables: `a && b` is true exactly when both
    are, false when `a` is false or (`a` true and `b` false); `a || b` dually."""

    def narrow(self, c: tuple, env: dict) -> tuple[dict, dict]:
        if c[0] in ("and", "or"):
            at, af = self.narrow(c[1], env)
            if c[0] == "and":
                bt, bf = self.narrow(c[2], at)
                return bt, self.join_env(af, bf)
            bt, bf = self.narrow(c[2], af)
            return self.join_env(at, bt), bf
        return super().narrow(c, env)


def check_program(funcs: list[tuple[str, list[int], tuple]], order: list[str], bounds: dict) -> dict:
    """The signature of each function is its parameters' TypeScript kinds
    (`bounds`); its body is checked against exactly that signature by the
    JavaScript kind checker (`jstypes.Typer`, check mode: every coercion position
    statically a Number), callees first. A body that needs a narrower signature
    than its TypeScript types (a parameter typed `number | null` used as a Number
    without a narrowing the checker follows) is rejected, never run on a smaller
    domain than tsc admits."""
    byname = {f: (ps, b) for f, ps, b in funcs}
    sigs: dict = {}
    rets: dict = {}
    for f in order:
        ps, body = byname[f]
        sig = bounds[f]
        if len(sig) != len(ps):
            raise RuntimeError(f"{f}: {len(ps)} parameters in the emitted JavaScript, {len(sig)} typed")
        c = Typer(ps, sig, sigs, rets, infer=False)
        c.run(body)
        sigs[f], rets[f] = sig, c.ret
    return sigs


class Translator(js2lhl.Translator):
    def __init__(self, tree: dict, bounds: dict) -> None:
        super().__init__(tree)
        self.bounds = bounds

    def run(self) -> list[str]:
        out = [self.func(fn) for fn in self.funcs.values()]
        order = self.check_recursion()
        self.check_stack(order)
        if set(self.bounds) != set(self.funcs):
            raise RuntimeError(f"typed functions {sorted(self.bounds)} vs emitted {sorted(self.funcs)}")
        try:
            sigs = check_program(out, order, self.bounds)
        except jstypes.TypeReject as e:
            raise js2lhl.Reject(str(e))
        return [f"  {{ name := {lean_module.lean_str(f)}, params := {ps}, sig := {jstypes.render_sig(sigs[f])},\n"
                f"    body := {jstypes.render_stmt(body)} }}" for f, ps, body in out]


def translate(path: str, module: str) -> str:
    src = open(path, encoding="utf-8").read()
    check_brackets(src)
    with tempfile.TemporaryDirectory(prefix="ts2lhl-") as d:
        tsproject.project(d, path)
        # The depth bound on the parse tree first: tsc's checking is superlinear
        # in nesting (a 3200-deep ?: chain: 68 s), so a deep program is rejected
        # before tsc checks it.
        deep = dump(d, "--depth-only").get("deep")
        if deep is not None:
            raise Reject(f"line {deep}: syntax nested deeper than {MAX_NESTING} nodes")
        err = tsproject.gate(d)
        if err is not None:
            raise Reject(f"tsc: {err}")
        bounds = check_ts(src, dump(d))
        js = tsproject.emit(d)
        try:
            tree = js2lhl.check_and_parse(js)
            js2lhl.check_nesting(tree)
            js2lhl.check_kinds(tree)
            funcs = Translator(tree, bounds).run()
        except js2lhl.Reject as e:
            raise Reject(f"emitted JavaScript: {e}")
    if len(funcs) > MAX_FUNCS:
        raise Reject(f"{len(funcs)} functions, more than {MAX_FUNCS} (Lean elaboration time grows quadratically)")
    out = lean_module.render(module, os.path.basename(path), "ts2lhl.py", funcs,
                             imports="TypeScript.Semantics.Interp", opens="Js")
    head = f"namespace {module}\nopen Js\n"
    if out.count(head) != 1:
        raise RuntimeError("unexpected module layout from lean_module.render")
    return out.replace(head, head + "\n" + MAX_REC_DEPTH + "\n", 1)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--module", required=True)
    a = ap.parse_args()
    sys.setrecursionlimit(20 * js2lhl.MAX_NESTING + 1000)
    # Exit 3 only for a deliberate rejection; any other exception is a frontend
    # bug (exit 1, an `error` in the drivers).
    try:
        print(translate(a.src, a.module))
    except Reject as e:
        print("REJECT " + " ".join(str(e).split()), file=sys.stderr)
        sys.exit(3)


if __name__ == "__main__":
    main()
