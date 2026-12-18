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

// The Kotlin frontend's view of a program: the resolved K2 FIR tree as JSON.
//
// A K2 compiler plugin (a FirAdditionalCheckersExtension file checker, so it runs
// after FIR resolution and checking, on the tree the JVM backend compiles), loaded
// by kt2lhl.py with -Xplugin into the pinned compiler (Languages/Kotlin/oracle.toml)
// while it compiles the program with the pinned flags: the program is compiled
// first, and kt2lhl.py reads the dump only if the compilation succeeds. The plugin
// only reads the tree; it writes the JSON to $LHL_FIRDUMP_OUT.
//
// Every node: "id" (the same number for the same object everywhere in the file),
// "k" (its runtime class), "line", "s"/"e" (source offsets), "fake" and "skind"
// (the source element kind: real, or which desugaring made it), "t" (the resolved
// type of an expression), named fields per node kind (below, the ids of its parts),
// "ch" (every child, in FirElement.acceptChildren's order) and "extra" (named parts
// that are not children). A node seen again is {"id", "dup": true, "k"}. A resolved
// reference carries its symbol: kind, callable id, receiver and parameter types.
//
//     java -cp firdump.jar:kotlin-compiler.jar lhl.firdump.FirDumpKt JAR
//         every FirElement class of the compiler jar JAR, one per line, with
//         "abstract" or "concrete" (an abstract class or interface is never the
//         runtime class of a node)
@file:OptIn(org.jetbrains.kotlin.fir.declarations.DirectDeclarationsAccess::class)
package lhl.firdump

import org.jetbrains.kotlin.compiler.plugin.CompilerPluginRegistrar
import org.jetbrains.kotlin.compiler.plugin.ExperimentalCompilerApi
import org.jetbrains.kotlin.compiler.plugin.registerExtension
import org.jetbrains.kotlin.config.CompilerConfiguration
import org.jetbrains.kotlin.diagnostics.DiagnosticReporter
import org.jetbrains.kotlin.fir.FirElement
import org.jetbrains.kotlin.fir.FirLabel
import org.jetbrains.kotlin.fir.FirSession
import org.jetbrains.kotlin.fir.analysis.checkers.MppCheckerKind
import org.jetbrains.kotlin.fir.analysis.checkers.context.CheckerContext
import org.jetbrains.kotlin.fir.analysis.checkers.declaration.DeclarationCheckers
import org.jetbrains.kotlin.fir.analysis.checkers.declaration.FirDeclarationChecker
import org.jetbrains.kotlin.fir.analysis.extensions.FirAdditionalCheckersExtension
import org.jetbrains.kotlin.fir.declarations.*
import org.jetbrains.kotlin.fir.expressions.*
import org.jetbrains.kotlin.fir.expressions.impl.FirResolvedArgumentList
import org.jetbrains.kotlin.fir.extensions.FirExtensionRegistrar
import org.jetbrains.kotlin.fir.references.FirNamedReference
import org.jetbrains.kotlin.fir.references.FirResolvedNamedReference
import org.jetbrains.kotlin.fir.symbols.FirBasedSymbol
import org.jetbrains.kotlin.fir.symbols.impl.FirCallableSymbol
import org.jetbrains.kotlin.fir.symbols.impl.FirFunctionSymbol
import org.jetbrains.kotlin.fir.types.FirTypeRef
import org.jetbrains.kotlin.fir.types.coneTypeOrNull
import org.jetbrains.kotlin.fir.types.resolvedType
import org.jetbrains.kotlin.fir.visitors.FirVisitorVoid
import java.util.IdentityHashMap

@OptIn(ExperimentalCompilerApi::class)
class Registrar : CompilerPluginRegistrar() {
    override val pluginId = "lhl-firdump"
    override val supportsK2 = true
    override fun ExtensionStorage.registerExtensions(configuration: CompilerConfiguration) {
        FirExtensionRegistrar.registerExtension(DumpRegistrar())
    }
}

class DumpRegistrar : FirExtensionRegistrar() {
    override fun ExtensionRegistrarContext.configurePlugin() { +::DumpCheckers }
}

class DumpCheckers(session: FirSession) : FirAdditionalCheckersExtension(session) {
    override val declarationCheckers = object : DeclarationCheckers() {
        override val fileCheckers = setOf(FileDumper)
    }
}

object FileDumper : FirDeclarationChecker<FirFile>(MppCheckerKind.Common) {
    context(context: CheckerContext, reporter: DiagnosticReporter)
    override fun check(declaration: FirFile) {
        val out = System.getenv("LHL_FIRDUMP_OUT") ?: error("LHL_FIRDUMP_OUT unset")
        val text = declaration.sourceFile?.getContentsAsStream()?.reader()?.readText() ?: ""
        val d = Dumper(declaration, text)
        val sb = StringBuilder()
        d.dump(declaration, sb)
        java.io.File(out).writeText(sb.toString())
    }
}

fun q(s: String?): String {
    if (s == null) return "null"
    val b = StringBuilder("\"")
    for (c in s) {
        when {
            c == '"' -> b.append("\\\"")
            c == '\\' -> b.append("\\\\")
            c < ' ' || c.code in 0x7f..0x9f || c.code in 0xd800..0xdfff || c == '\u2028' || c == '\u2029' ->
                b.append(String.format("\\u%04x", c.code))
            else -> b.append(c)
        }
    }
    return b.append('"').toString()
}

class Dumper(val file: FirFile, val text: String) {
    val ids = IdentityHashMap<Any, Int>()
    val done = IdentityHashMap<FirElement, Boolean>()
    fun id(x: Any?): String = if (x == null) "null" else ids.getOrPut(x) { ids.size }.toString()

    fun type(e: FirExpression): String = try { e.resolvedType.toString() } catch (t: Throwable) { "?" }
    fun type(r: FirTypeRef?): String = r?.coneTypeOrNull?.toString() ?: "?"

    fun sym(s: FirBasedSymbol<*>?): String {
        if (s == null) return "null"
        val f = StringBuilder("{\"id\":${id(s)},\"symk\":${q(s.javaClass.simpleName)}")
        if (s is FirCallableSymbol<*>) {
            f.append(",\"cid\":${q(s.callableId.toString())}")
            f.append(",\"recvT\":${q(s.resolvedReceiverType?.toString())}")
            f.append(",\"dispT\":${q(s.dispatchReceiverType?.toString())}")
            f.append(",\"ret\":${q(try { s.resolvedReturnType.toString() } catch (t: Throwable) { "?" })}")
        }
        if (s is FirFunctionSymbol<*>) {
            f.append(",\"params\":[" + s.valueParameterSymbols.joinToString(",") {
                q(try { it.resolvedReturnType.toString() } catch (t: Throwable) { "?" }) } + "]")
            f.append(",\"vararg\":${s.valueParameterSymbols.any { it.isVararg }}")
        }
        return f.append("}").toString()
    }

    fun dump(e: FirElement, sb: StringBuilder) {
        if (done.containsKey(e)) {
            sb.append("{\"id\":${id(e)},\"dup\":true,\"k\":${q(e.javaClass.name)}}")
            return
        }
        done[e] = true
        val src = e.source
        sb.append("{\"id\":${id(e)},\"k\":${q(e.javaClass.name)}")
        if (src != null) {
            val line = file.sourceFileLinesMapping?.getLineByOffset(src.startOffset)?.plus(1)
            sb.append(",\"line\":$line,\"s\":${src.startOffset},\"e\":${src.endOffset},\"fake\":${src.kind.toString().contains("Fake")},\"skind\":${q(src.kind.javaClass.simpleName)}")
        }
        val named = mutableListOf<FirElement>()
        fun ref(key: String, x: FirElement?) {
            sb.append(",${q(key)}:${id(x)}")
            if (x != null) named.add(x)
        }
        fun refs(key: String, xs: List<FirElement>) {
            sb.append(",${q(key)}:[" + xs.joinToString(",") { id(it) } + "]")
            named.addAll(xs)
        }
        if (e is FirExpression) sb.append(",\"t\":${q(type(e))}")
        if (e is org.jetbrains.kotlin.fir.FirAnnotationContainer) sb.append(",\"ann\":${e.annotations.size}")
        when (e) {
            is FirFile -> { refs("decls", e.declarations); sb.append(",\"imports\":${e.imports.size},\"pkg\":${q(e.packageDirective.packageFqName.asString())}") }
            is FirNamedFunction -> {
                sb.append(",\"name\":${q(e.name.asString())},\"sym\":${id(e.symbol)},\"rt\":${q(type(e.returnTypeRef))}")
                refs("params", e.valueParameters); ref("body", e.body)
                val s = e.status
                sb.append(",\"vis\":${q(s.visibility.name)},\"mod\":${q(s.modality?.name)},\"flags\":[" + listOfNotNull(
                    "inline".takeIf { s.isInline }, "tailrec".takeIf { s.isTailRec }, "suspend".takeIf { s.isSuspend },
                    "operator".takeIf { s.isOperator }, "infix".takeIf { s.isInfix }, "external".takeIf { s.isExternal },
                    "expect".takeIf { s.isExpect }, "actual".takeIf { s.isActual }, "override".takeIf { s.isOverride }).joinToString(",") { q(it) } + "]")
                sb.append(",\"recvParam\":${e.receiverParameter != null},\"typeParams\":${e.typeParameters.size},\"ctxParams\":${e.contextParameters.size},\"isLocal\":${e.isLocal}")
            }
            is FirValueParameter -> sb.append(",\"name\":${q(e.name.asString())},\"sym\":${id(e.symbol)},\"rt\":${q(type(e.returnTypeRef))},\"default\":${e.defaultValue != null},\"vararg\":${e.isVararg},\"crossinline\":${e.isCrossinline},\"noinline\":${e.isNoinline},\"pkind\":${q(e.valueParameterKind.name)}")
            is FirProperty -> {
                sb.append(",\"name\":${q(e.name.asString())},\"sym\":${id(e.symbol)},\"rt\":${q(type(e.returnTypeRef))},\"isVar\":${e.isVar},\"isLocal\":${e.isLocal},\"delegate\":${e.delegate != null},\"recvParam\":${e.receiverParameter != null},\"const\":${e.status.isConst},\"lateinit\":${e.status.isLateInit}")
                ref("init", e.initializer)
            }
            else -> {}
        }
        if (e is FirQualifiedAccessExpression) {
            val r = e.calleeReference
            sb.append(",\"rname\":${q((r as? FirNamedReference)?.name?.asString())},\"rk\":${q(r.javaClass.simpleName)}")
            sb.append(",\"ref\":${sym((r as? FirResolvedNamedReference)?.resolvedSymbol)}")
            ref("recv", e.explicitReceiver); ref("dr", e.dispatchReceiver); ref("er", e.extensionReceiver)
            sb.append(",\"targs\":${e.typeArguments.size},\"ctxArgs\":${e.contextArguments.size}")
        }
        if (e is FirCall) {
            val al = e.argumentList
            refs("args", al.arguments)
            if (al is FirResolvedArgumentList) sb.append(",\"map\":[" + al.mapping.values.joinToString(",") { q(it.name.asString()) } + "]")
            val callee = ((e as? FirQualifiedAccessExpression)?.calleeReference as? FirResolvedNamedReference)?.resolvedSymbol
            if (callee is FirFunctionSymbol<*>) sb.append(",\"pnames\":[" + callee.valueParameterSymbols.joinToString(",") { q(it.name.asString()) } + "]")
        }
        when (e) {
            is FirFunctionCall -> sb.append(",\"origin\":${q(e.origin.name)}")
            else -> {}
        }
        when (e) {
            is FirComponentCall -> sb.append(",\"ci\":${e.componentIndex}")
            is FirLiteralExpression -> sb.append(",\"kind\":${q(e.kind.toString())},\"value\":${q(e.value?.toString())},\"src\":${q(src?.let { text.substring(it.startOffset, it.endOffset) })}")
            is FirSmartCastExpression -> { ref("orig", e.originalExpression); sb.append(",\"stable\":${e.isStable},\"st\":${q(type(e.smartcastType))}") }
            is FirComparisonExpression -> { sb.append(",\"op\":${q(e.operation.name)}"); ref("call", e.compareToCall) }
            is FirEqualityOperatorCall -> sb.append(",\"op\":${q(e.operation.name)}")
            is FirBooleanOperatorExpression -> { sb.append(",\"op\":${q(e.kind.name)}"); ref("l", e.leftOperand); ref("r", e.rightOperand) }
            is FirElvisExpression -> { ref("l", e.lhs); ref("r", e.rhs) }
            is FirWhenExpression -> { ref("subj", e.subjectVariable); refs("branches", e.branches); sb.append(",\"usedAsExpr\":${e.usedAsExpression}") }
            is FirWhenBranch -> { ref("cond", e.condition); ref("res", e.result); sb.append(",\"guard\":${e.hasGuard}") }
            is FirLoop -> { ref("cond", e.condition); ref("block", e.block); sb.append(",\"label\":${q(e.label?.name)}") }
            is FirLoopJump -> sb.append(",\"target\":${id(e.target.labeledElement)},\"label\":${q(e.target.labelName)}")
            is FirReturnExpression -> { ref("res", e.result); sb.append(",\"target\":${id(e.target.labeledElement)}") }
            is FirBlock -> refs("stmts", e.statements)
            is FirVariableAssignment -> { ref("lv", e.lValue); ref("rv", e.rValue) }
            is FirThrowExpression -> ref("exc", e.exception)
            is FirDesugaredAssignmentValueReferenceExpression -> ref("of", e.expressionRef.value)
            is FirVarargArgumentsExpression -> refs("elems", e.arguments)
            is FirTypeOperatorCall -> sb.append(",\"op\":${q(e.operation.name)}")
            else -> {}
        }
        if (e is FirNamedFunction) sb.append(",\"fsym\":${id(e.symbol)}")
        // Children, in the tree's own order; then any named node not among them.
        sb.append(",\"ch\":[")
        var first = true
        e.acceptChildren(object : FirVisitorVoid() {
            override fun visitElement(element: FirElement) {
                if (!first) sb.append(",")
                first = false
                dump(element, sb)
            }
        })
        sb.append("]")
        val extra = named.filter { !done.containsKey(it) }
        if (extra.isNotEmpty()) {
            sb.append(",\"extra\":[")
            extra.forEachIndexed { i, x -> if (i > 0) sb.append(","); dump(x, sb) }
            sb.append("]")
        }
        sb.append("}")
    }
}

/** Every FIR element class of the compiler jar (FirElement subtypes), abstract or concrete. */
fun main(args: Array<String>) {
    val loader = FirElement::class.java.classLoader
    val classes = java.util.jar.JarFile(args[0]).use { jar ->
        jar.entries().asSequence().map { it.name }
            .filter { it.startsWith("org/jetbrains/kotlin/fir/") && it.endsWith(".class") }
            .map { it.removeSuffix(".class").replace('/', '.') }
            .mapNotNull { n -> try { Class.forName(n, false, loader) } catch (t: Throwable) { null } }
            .filter { FirElement::class.java.isAssignableFrom(it) }
            .sortedBy { it.name }.toList()
    }
    for (c in classes) {
        val abstract = c.isInterface || java.lang.reflect.Modifier.isAbstract(c.modifiers)
        println(c.name + " " + (if (abstract) "abstract" else "concrete"))
    }
}
