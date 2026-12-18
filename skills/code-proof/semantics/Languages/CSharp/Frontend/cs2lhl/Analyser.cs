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

// cs2lhl's analyser: compile a C# program with the pinned Roslyn (the options of
// `../../oracle.toml`), then translate its methods from the semantic model's
// IOperation trees into the Lean C# slice (`../../Semantics/Syntax.lean`).
//
//   Analyser.dll REFPACK_DIR PROGRAM.cs   -> JSON list of Lean `Func` literals (exit 0)
//                                            or one stderr line `REJECT <reason>` (exit 3)
//   Analyser.dll --kinds                  -> every SyntaxKind and OperationKind of the pinned
//                                            Roslyn, then `table:<kind> <verdict> <reason>` lines
//
// Anything else is an internal error (exit 1), never a rejection.
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using System.Text.RegularExpressions;
using System.Threading;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;

sealed class Reject : Exception { public Reject(string m) : base(m) { } }

static class Program {
  static int Main(string[] args) {
    int rc = 1;
    // A thread with a large stack: the translation recurses over a tree whose depth
    // is bounded (MaxDepth), Roslyn's own passes too.
    var t = new Thread(() => { rc = Run(args); }, 256 << 20);
    t.Start();
    t.Join();
    return rc;
  }

  static int Run(string[] args) {
    if (args.Length == 1 && args[0] == "--kinds") {
      var sb = new StringBuilder();
      foreach (var k in Table.SyntaxKinds().Concat(Table.OperationKinds()).OrderBy(k => k, StringComparer.Ordinal)) sb.Append(k).Append('\n');
      foreach (var kv in Table.Kinds.OrderBy(kv => kv.Key, StringComparer.Ordinal))
        sb.Append("table:").Append(kv.Key).Append(' ').Append(kv.Value.Verdict).Append(' ').Append(kv.Value.Reason).Append('\n');
      Console.Out.Write(sb.ToString());
      return 0;
    }
    if (args.Length != 2) { Console.Error.WriteLine("usage: Analyser REFPACK_DIR PROGRAM.cs | --kinds"); return 1; }
    try {
      var funcs = new Analyser(args[0], File.ReadAllText(args[1])).Translate();
      var sb = new StringBuilder("[");
      for (int i = 0; i < funcs.Count; i++) { if (i > 0) sb.Append(','); sb.Append(Json(funcs[i])); }
      sb.Append(']');
      Console.Out.Write(sb.ToString());
      return 0;
    } catch (Reject r) {
      Console.Error.WriteLine("REJECT " + Regex.Replace(r.Message, @"\s+", " ").Trim());
      return 3;
    }
  }

  static string Json(string s) {
    var sb = new StringBuilder("\"");
    foreach (var c in s) {
      if (c == '"' || c == '\\') sb.Append('\\').Append(c);
      else if (c < 0x20 || c > 0x7e) sb.Append($"\\u{(int)c:x4}");
      else sb.Append(c);
    }
    return sb.Append('"').ToString();
  }
}

enum ST { Int, Long, Bool, NInt, NLong, List, Tuple, Void }

sealed class Analyser {
  // Static bounds (README, "Limits"): syntax nesting, program size, call chain.
  public const int MaxDepth = 200;
  public const int MaxNodes = 20000;
  public const int MaxCallDepth = 64;
  // The emitted lookup lemmas (`rfl`, Core/Frontend/lean_module.py) cost quadratic time
  // in the number of methods: 100 methods elaborate in 9 s, 200 in 32 s (measured).
  public const int MaxMethods = 64;
  // The lookup lemmas compare method names character by character: 64 methods with
  // 1000-character names sharing a prefix exceed the drivers' 300 s (found by testing);
  // elaboration is linear in the shared length (64 methods: 16 characters 15 s, 32
  // characters 27 s, 64 characters 56 s, measured).
  public const int MaxNameLength = 32;
  const int MaxTupleArity = 7;
  // A value tuple is a struct: one nested 14 levels deep in pairs of long (16384 fields,
  // 128 KiB) makes the pinned JIT throw InvalidProgramException where 13 levels (64 KiB)
  // run (measured; found by testing). Every tuple type in a program has at most this
  // many scalar fields (at most 16 bytes each: a long? is 16), far below that size.
  public const int MaxTupleLeaves = 64;

  readonly string src;
  readonly string refpack;
  CSharpCompilation comp = null!;
  SemanticModel model = null!;
  INamedTypeSymbol cls = null!;
  readonly Dictionary<ISymbol, int> slots = new(SymbolEqualityComparer.Default);
  int nextSlot;
  readonly Dictionary<string, HashSet<string>> calls = new();
  string current = "";

  public Analyser(string refpack, string src) { this.refpack = refpack; this.src = src; }

  static Reject R(string m) => new Reject(m);

  // ---------------------------------------------------------------- compile first
  public List<string> Translate() {
    var parse = new CSharpParseOptions(LanguageVersion.CSharp14, DocumentationMode.Parse, SourceCodeKind.Regular);
    var tree = CSharpSyntaxTree.ParseText(src, parse, "prog.cs");
    CheckShape(tree.GetRoot());
    var refs = Directory.GetFiles(refpack, "*.dll").OrderBy(p => p, StringComparer.Ordinal).Select(p => MetadataReference.CreateFromFile(p));
    var opts = new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary,
      optimizationLevel: OptimizationLevel.Debug, checkOverflow: false,
      nullableContextOptions: NullableContextOptions.Enable, deterministic: true);
    comp = CSharpCompilation.Create("prog", new[] { tree }, refs, opts);
    using (var ms = new MemoryStream()) {
      var emitted = comp.Emit(ms);
      var errors = emitted.Diagnostics.Where(d => d.Severity == DiagnosticSeverity.Error).ToList();
      if (!emitted.Success || errors.Count > 0)
        throw R("compile: " + string.Join("; ", errors.Take(3).Select(d => $"{d.Id} {d.GetMessage()}")));
      // Nullable-reference warnings (CS8600-CS8799): the program may hold or dereference a
      // null reference. CS8629 (`Nullable<T>.Value` of a value that may be null) is modelled:
      // InvalidOperationException.
      var nullable = emitted.Diagnostics.Where(d => d.Severity == DiagnosticSeverity.Warning
        && Regex.IsMatch(d.Id, @"^CS8[67][0-9][0-9]$") && d.Id != "CS8629").ToList();
      if (nullable.Count > 0)
        throw R("nullable warning: " + string.Join("; ", nullable.Take(3).Select(d => $"{d.Id} {d.GetMessage()}")));
    }
    model = comp.GetSemanticModel(tree);
    var root = (CompilationUnitSyntax)tree.GetRoot();
    CheckKinds(root);
    return TranslateUnit(root);
  }

  // Depth and size, iteratively, before anything recurses over the tree.
  static void CheckShape(SyntaxNode root) {
    var stack = new Stack<(SyntaxNode, int)>();
    stack.Push((root, 1));
    int count = 0;
    while (stack.Count > 0) {
      var (n, d) = stack.Pop();
      if (++count > MaxNodes) throw R($"program size: more than {MaxNodes} syntax nodes");
      if (d > MaxDepth) throw R($"nesting depth: syntax nested deeper than {MaxDepth}");
      foreach (var c in n.ChildNodes()) stack.Push((c, d + 1));
    }
  }

  // Every node, token and trivia kind against the table.
  void CheckKinds(SyntaxNode root) {
    foreach (var x in root.DescendantNodesAndTokensAndSelf(descendIntoTrivia: true)) {
      Classified("syntax:" + x.Kind());
      if (x.IsToken) {
        var tok = x.AsToken();
        // Identifiers on their raw text: ASCII letters, digits and _ (a verbatim @ prefix
        // allowed). Non-ASCII letters, \uXXXX escapes and formatting characters (which
        // Roslyn drops from the name) are rejected: method names reach the oracle's
        // reflection lookup, the Lean lookup lemmas and the case lines, and only ASCII
        // names are checked to mean the same on all of them.
        if (tok.IsKind(SyntaxKind.IdentifierToken) && !Regex.IsMatch(tok.Text, @"^@?[A-Za-z_][A-Za-z0-9_]*$"))
          throw R($"identifier {Regex.Escape(tok.Text)}: only ASCII identifiers (letters, digits, _), no Unicode letters, escapes or formatting characters");
        if (tok.IsKind(SyntaxKind.NumericLiteralToken) && !Regex.IsMatch(tok.Text, @"^[0-9]+(_+[0-9]+)*L?$"))
          throw R($"literal {tok.Text}: only decimal integer literals, optionally with the suffix L (no hexadecimal, binary, real or unsigned literals, no lower-case l)");
        foreach (var tr in x.AsToken().LeadingTrivia.Concat(x.AsToken().TrailingTrivia)) Classified("syntax:" + tr.Kind());
      }
    }
    foreach (var md in root.DescendantNodes().OfType<MethodDeclarationSyntax>()) {
      var op = model.GetOperation(md) ?? throw R("method without an operation tree");
      foreach (var o in op.DescendantsAndSelf()) {
        Classified("op:" + o.Kind);
        if (o.Type != null) TupleSize(o.Type);
      }
      var ms = model.GetDeclaredSymbol(md);
      if (ms != null) { TupleSize(ms.ReturnType); foreach (var p in ms.Parameters) TupleSize(p.Type); }
    }
  }

  // The number of scalar fields of a value tuple type (a non-tuple type is one).
  static int Leaves(ITypeSymbol t, int depth) {
    if (depth > MaxDepth) throw R("tuple type nested too deeply");
    if (t is INamedTypeSymbol nt && nt.IsTupleType) {
      long n = 0;
      foreach (var e in nt.TupleElements) { n += Leaves(e.Type, depth + 1); if (n > MaxTupleLeaves) break; }
      return (int)Math.Min(n, MaxTupleLeaves + 1);
    }
    return 1;
  }

  static void TupleSize(ITypeSymbol t) {
    if (Leaves(t, 0) > MaxTupleLeaves)
      throw R($"tuple size: a value tuple type with more than {MaxTupleLeaves} scalar fields ({t.ToDisplayString().Substring(0, Math.Min(60, t.ToDisplayString().Length))}...)");
  }

  static void Classified(string k) {
    if (!Table.Kinds.TryGetValue(k, out var v)) throw R($"unclassified kind {k}");
    if (v.Verdict == "rejected") throw R($"{k.Substring(k.IndexOf(':') + 1)}: {v.Reason}");
  }

  // ---------------------------------------------------------------- program shape
  static readonly HashSet<string> Usings = new() { "System", "System.Collections.Generic" };
  static readonly Regex Ident = new(@"^[A-Za-z_][A-Za-z0-9_]*$");

  List<string> TranslateUnit(CompilationUnitSyntax root) {
    if (root.Externs.Count > 0 || root.AttributeLists.Count > 0) throw R("extern alias or assembly attributes");
    foreach (var u in root.Usings) {
      if (u.StaticKeyword.IsKind(SyntaxKind.StaticKeyword) || u.Alias != null || u.GlobalKeyword.IsKind(SyntaxKind.GlobalKeyword)
          || u.UnsafeKeyword.IsKind(SyntaxKind.UnsafeKeyword) || u.NamespaceOrType == null || !Usings.Contains(u.NamespaceOrType.ToString()))
        throw R($"using directive: only `using System;` and `using System.Collections.Generic;` ({u.ToString().Trim()})");
    }
    if (root.Members.Count != 1 || root.Members[0] is not ClassDeclarationSyntax cd)
      throw R("program shape: exactly one static class and nothing else at the top level");
    var mods = cd.Modifiers.Select(m => m.Kind()).ToHashSet();
    if (!mods.Contains(SyntaxKind.StaticKeyword) || mods.Any(m => m is not (SyntaxKind.StaticKeyword or SyntaxKind.PublicKeyword or SyntaxKind.InternalKeyword)))
      throw R("class modifiers: the class must be `static` (optionally public or internal), nothing else");
    if (cd.TypeParameterList != null || cd.BaseList != null || cd.AttributeLists.Count > 0 || cd.ParameterList != null || cd.ConstraintClauses.Count > 0)
      throw R("class shape: no generics, base list, primary constructor or attributes");
    cls = model.GetDeclaredSymbol(cd) ?? throw R("class without a symbol");
    if (cd.Members.Count > MaxMethods) throw R($"program size: more than {MaxMethods} methods");
    var methods = new List<(MethodDeclarationSyntax, IMethodSymbol)>();
    var names = new HashSet<string>();
    foreach (var m in cd.Members) {
      if (m is not MethodDeclarationSyntax md) throw R($"class member: only static methods ({m.Kind()})");
      var ms = model.GetDeclaredSymbol(md) ?? throw R("method without a symbol");
      CheckMethodShape(md, ms);
      if (!names.Add(ms.Name)) throw R($"overloads: method {ms.Name} declared twice");
      methods.Add((md, ms));
    }
    var funcs = new List<string>();
    foreach (var (md, ms) in methods) funcs.Add(TranslateMethod(md, ms));
    CheckCallGraph(names);
    return funcs;
  }

  void CheckMethodShape(MethodDeclarationSyntax md, IMethodSymbol ms) {
    var mods = md.Modifiers.Select(m => m.Kind()).ToHashSet();
    if (!mods.Contains(SyntaxKind.StaticKeyword) || mods.Any(m => m is not (SyntaxKind.StaticKeyword or SyntaxKind.PublicKeyword
        or SyntaxKind.PrivateKeyword or SyntaxKind.InternalKeyword)))
      throw R($"method modifiers: {ms.Name} must be static (optionally public, private or internal), nothing else");
    if (md.TypeParameterList != null || md.AttributeLists.Count > 0 || md.ExplicitInterfaceSpecifier != null || md.ConstraintClauses.Count > 0)
      throw R($"method shape: {ms.Name} has generics, attributes or an interface specifier");
    if (!Ident.IsMatch(ms.Name)) throw R($"method name: {ms.Name} is not an ASCII identifier");
    if (ms.Name.Length > MaxNameLength) throw R($"method name: longer than {MaxNameLength} characters");
    if (ms.ReturnsByRef || ms.ReturnsByRefReadonly || ms.IsAsync || ms.IsExtensionMethod || ms.IsPartialDefinition || ms.PartialImplementationPart != null)
      throw R($"method shape: {ms.Name} returns by ref, is async, an extension or partial");
    if (!ms.ReturnsVoid) SliceType(ms.ReturnType, $"result of {ms.Name}");
    foreach (var p in ms.Parameters) {
      if (p.RefKind != RefKind.None || p.IsParams || p.HasExplicitDefaultValue || p.IsThis || p.ScopedKind != ScopedKind.None)
        throw R($"parameter {p.Name} of {ms.Name}: only value parameters (no ref, out, in, params, default value)");
      var t = SliceType(p.Type, $"parameter {p.Name} of {ms.Name}");
      if (t == ST.Tuple) throw R($"parameter {p.Name} of {ms.Name}: tuple parameters are not in the slice");
    }
  }

  // ---------------------------------------------------------------- types
  ST SliceType(ITypeSymbol? t, string what) {
    if (t == null) throw R($"type of {what}: none");
    switch (t.SpecialType) {
      case SpecialType.System_Int32: return ST.Int;
      case SpecialType.System_Int64: return ST.Long;
      case SpecialType.System_Boolean: return ST.Bool;
      case SpecialType.System_Void: return ST.Void;
    }
    if (t is INamedTypeSymbol nt) {
      if (nt.OriginalDefinition.SpecialType == SpecialType.System_Nullable_T) {
        var u = nt.TypeArguments[0].SpecialType;
        if (u == SpecialType.System_Int32) return ST.NInt;
        if (u == SpecialType.System_Int64) return ST.NLong;
      } else if (IsListLong(nt)) {
        // A nullable annotation (List<long>?, also every `var` local of a reference type)
        // changes no run-time behaviour; no accepted expression produces a null list.
        return ST.List;
      } else if (nt.IsTupleType) {
        if (nt.TupleElements.Length > MaxTupleArity) throw R($"type of {what}: tuples of more than {MaxTupleArity} elements");
        foreach (var e in nt.TupleElements) if (SliceType(e.Type, what) == ST.Void) throw R($"type of {what}: void tuple element");
        return ST.Tuple;
      }
    }
    throw R($"type of {what}: {t.ToDisplayString()} is not in the slice (int, long, bool, int?, long?, List<long>, value tuples of these)");
  }

  static bool IsListLong(ITypeSymbol? t) =>
    t is INamedTypeSymbol nt && nt.OriginalDefinition.ToDisplayString() == "System.Collections.Generic.List<T>"
      && nt.ContainingAssembly?.Name == "System.Collections" && nt.TypeArguments.Length == 1
      && nt.TypeArguments[0].SpecialType == SpecialType.System_Int64;

  ST TypeOf(IOperation op) => SliceType(op.Type, $"`{Short(op)}`");

  static string Short(IOperation op) {
    var s = Regex.Replace(op.Syntax.ToString(), @"\s+", " ");
    return s.Length > 60 ? s.Substring(0, 60) + "..." : s;
  }

  static bool Nullable(ST t) => t is ST.NInt or ST.NLong;
  static bool Integral(ST t) => t is ST.Int or ST.Long;
  static string Width(ST t) => t is ST.Int or ST.NInt ? ".i32" : ".i64";

  // Tuple types equal up to element names.
  static bool SameType(ITypeSymbol? a, ITypeSymbol? b) =>
    a != null && b != null && SymbolEqualityComparer.Default.Equals(
      a is INamedTypeSymbol na && na.IsTupleType ? na.TupleUnderlyingType ?? na : a,
      b is INamedTypeSymbol nb && nb.IsTupleType ? nb.TupleUnderlyingType ?? nb : b)
    || (a is INamedTypeSymbol x && b is INamedTypeSymbol y && x.IsTupleType && y.IsTupleType
        && x.TupleElements.Length == y.TupleElements.Length
        && x.TupleElements.Zip(y.TupleElements).All(p => SameType(p.First.Type, p.Second.Type)));

  // ---------------------------------------------------------------- methods
  string TranslateMethod(MethodDeclarationSyntax md, IMethodSymbol ms) {
    slots.Clear();
    nextSlot = 0;
    current = ms.Name;
    calls[current] = new HashSet<string>();
    var body = model.GetOperation(md) as IMethodBodyOperation ?? throw R($"method {ms.Name}: no body");
    if (body.BlockBody != null && body.ExpressionBody != null) throw R("method with two bodies");
    var b = body.BlockBody ?? body.ExpressionBody ?? throw R($"method {ms.Name}: no body");
    var ps = new List<string>();
    foreach (var p in ms.Parameters) ps.Add($"({Slot(p)}, {TyLean(SliceType(p.Type, p.Name))})");
    var bodyLean = Stmt(b);
    return $"{{ name := \"{ms.Name}\", params := [{string.Join(", ", ps)}], body := {bodyLean} }}";
  }

  static string TyLean(ST t) => t switch {
    ST.Int => ".int", ST.Long => ".long", ST.Bool => ".bool", ST.NInt => ".nint", ST.NLong => ".nlong", ST.List => ".list",
    _ => throw R("parameter type outside the slice")
  };

  int Slot(ISymbol s) {
    if (!slots.TryGetValue(s, out var i)) { i = nextSlot++; slots[s] = i; }
    return i;
  }

  // A slot no variable uses (a temporary of the translation).
  int FreshSlot() => nextSlot++;

  void CheckCallGraph(HashSet<string> names) {
    // No recursion (a cycle in the call graph), and no call chain longer than MaxCallDepth.
    var depth = new Dictionary<string, int>();
    var onPath = new HashSet<string>();
    int Visit(string f) {
      if (depth.TryGetValue(f, out var d)) return d;
      if (!onPath.Add(f)) throw R($"recursion: {f} calls itself, directly or through other methods (stack overflow is fatal in .NET)");
      int m = 0;
      foreach (var g in calls[f].OrderBy(x => x, StringComparer.Ordinal)) m = Math.Max(m, Visit(g));
      onPath.Remove(f);
      return depth[f] = m + 1;
    }
    foreach (var f in names.OrderBy(x => x, StringComparer.Ordinal))
      if (Visit(f) > MaxCallDepth) throw R($"call depth: a call chain from {f} is longer than {MaxCallDepth} methods");
  }

  // ---------------------------------------------------------------- statements
  string Block(IEnumerable<IOperation> ops) => $"(.block [{string.Join(", ", ops.Select(Stmt).Where(s => s != ".skip"))}])";

  string Stmt(IOperation op) {
    switch (op) {
      case IBlockOperation b: return Block(b.Operations);
      case IVariableDeclarationGroupOperation g: {
        var parts = new List<string>();
        foreach (var d in g.Declarations) {
          if (d.Initializer != null) throw R("declaration with a shared initializer");
          foreach (var v in d.Declarators) {
            if (v.Initializer == null) continue;   // definite assignment: assigned before every read
            if (v.Symbol.IsRef || v.Symbol.IsUsing || v.Symbol.IsFixed) throw R($"local {v.Symbol.Name}: ref, using or fixed");
            var t = SliceType(v.Symbol.Type, $"local {v.Symbol.Name}");
            parts.Add($"(.assign {Slot(v.Symbol)} {Value(v.Initializer.Value, v.Symbol.Type)})");
          }
        }
        return parts.Count == 0 ? ".skip" : parts.Count == 1 ? parts[0] : $"(.block [{string.Join(", ", parts)}])";
      }
      case IExpressionStatementOperation es: return ExprStmt(es.Operation);
      case IThrowOperation th: return Throw(th);
      case IEmptyOperation: return ".skip";
      case IConditionalOperation c when c.Type == null: {
        var e = c.WhenFalse == null ? ".skip" : Stmt(c.WhenFalse);
        return $"(.ite {Cond(c.Condition)} {Stmt(c.WhenTrue)} {e})";
      }
      case IWhileLoopOperation w: {
        if (w.ConditionIsUntil || w.Condition == null) throw R("loop form");
        return w.ConditionIsTop ? $"(.loop (some {Cond(w.Condition)}) .skip {Stmt(w.Body)})"
                                : $"(.doLoop {Stmt(w.Body)} {Cond(w.Condition)})";
      }
      case IForLoopOperation f: {
        var before = f.Before.Select(Stmt).Where(s => s != ".skip").ToList();
        var cond = f.Condition == null ? "none" : $"(some {Cond(f.Condition)})";
        var loop = $"(.loop {cond} {Block(f.AtLoopBottom)} {Stmt(f.Body)})";
        return before.Count == 0 ? loop : $"(.block [{string.Join(", ", before)}, {loop}])";
      }
      case IBranchOperation br:
        if (br.BranchKind == BranchKind.Break) return ".brk";
        if (br.BranchKind == BranchKind.Continue) return ".cont";
        throw R($"jump: {br.BranchKind}");
      case IReturnOperation r:
        if (r.Kind != OperationKind.Return) throw R("yield");
        if (r.ReturnedValue == null) return "(.ret none)";
        return $"(.ret (some {Value(r.ReturnedValue, MethodReturnType())}))";
      default:
        throw R($"statement outside the slice: {op.Kind} `{Short(op)}`");
    }
  }

  ITypeSymbol MethodReturnType() => cls.GetMembers(current).OfType<IMethodSymbol>().Single().ReturnType;

  static readonly HashSet<string> Exceptions = new() {
    "System.Exception", "System.ArgumentException", "System.ArgumentOutOfRangeException", "System.InvalidOperationException" };

  string Throw(IThrowOperation th) {
    var e = th.Exception;
    if (e is IConversionOperation cv && cv.Conversion.IsImplicit && cv.Conversion.IsReference) e = cv.Operand;
    if (e is not IObjectCreationOperation oc || oc.Initializer != null || oc.Constructor == null
        || !Exceptions.Contains(oc.Constructor.ContainingType.ToDisplayString()))
      throw R($"throw: only `throw new C(\"...\")` with C one of {string.Join(", ", Exceptions.OrderBy(x => x))}");
    foreach (var a in oc.Arguments) {
      if (a.ArgumentKind != ArgumentKind.Explicit || a.Value is not ILiteralOperation lit || lit.Type?.SpecialType != SpecialType.System_String
          || !lit.ConstantValue.HasValue || lit.ConstantValue.Value == null)
        throw R("throw: exception constructor arguments must be string literals");
      if (a.Parameter == null || a.Parameter.Type.SpecialType != SpecialType.System_String) throw R("throw: constructor parameter not a string");
    }
    return $"(.throw \"{oc.Constructor.ContainingType.Name}\")";
  }

  string ExprStmt(IOperation e) {
    switch (e) {
      case IThrowOperation th: return Throw(th);
      case ISimpleAssignmentOperation a: {
        if (a.IsRef) throw R("ref assignment");
        if (a.Target is ILocalReferenceOperation or IParameterReferenceOperation)
          return $"(.assign {LocalSlot(a.Target)} {Value(a.Value, a.Target.Type!)})";
        if (a.Target is IPropertyReferenceOperation pr && IsListIndexer(pr.Property)) {
          var (l, i) = Indexer(pr);
          return $"(.expr (.setIndex {l} {i} {Value(a.Value, pr.Type!)}))";
        }
        throw R($"assignment target: only locals, parameters and List<long> elements (`{Short(a.Target)}`)");
      }
      case ICompoundAssignmentOperation ca: {
        if (ca.Target is not (ILocalReferenceOperation or IParameterReferenceOperation))
          throw R($"compound assignment target: only locals and parameters (`{Short(ca.Target)}`)");
        if (ca.OperatorMethod != null || ca.IsChecked || !ca.InConversion.IsIdentity || !ca.OutConversion.IsIdentity)
          throw R("compound assignment with a conversion or a user-defined or checked operator");
        var t = TypeOf(ca.Target);
        if (!(Integral(t) || Nullable(t)) || !SameType(ca.Value.Type, ca.Target.Type))
          throw R($"compound assignment on {ca.Target.Type}: only int, long, int?, long? with an operand of the same type");
        var op = ArithOp(ca.OperatorKind) ?? throw R($"compound assignment operator {ca.OperatorKind}");
        var x = LocalSlot(ca.Target);
        var form = Nullable(t) ? ".lifted" : ".bin";
        if (ca.IsLifted != Nullable(t)) throw R("compound assignment: lifted form mismatch");
        return $"(.assign {x} ({form} {Width(t)} {op} (.var {x}) {Expr(ca.Value)}))";
      }
      case IIncrementOrDecrementOperation inc: {
        if (inc.Target is not (ILocalReferenceOperation or IParameterReferenceOperation))
          throw R($"++/-- target: only locals and parameters (`{Short(inc.Target)}`)");
        if (inc.OperatorMethod != null || inc.IsChecked) throw R("++/-- user-defined or checked");
        var t = TypeOf(inc.Target);
        if (!(Integral(t) || Nullable(t)) || inc.IsLifted != Nullable(t)) throw R($"++/-- on {inc.Target.Type}: only int, long, int?, long?");
        var x = LocalSlot(inc.Target);
        var op = inc.Kind == OperationKind.Increment ? ".add" : ".sub";
        var form = Nullable(t) ? ".lifted" : ".bin";
        return $"(.assign {x} ({form} {Width(t)} {op} (.var {x}) (.const (.int 1))))";
      }
      case IDeconstructionAssignmentOperation d: return Deconstruct(d);
      case IInvocationOperation inv: return $"(.expr {Invocation(inv, statement: true)})";
      default:
        throw R($"expression statement outside the slice: {e.Kind} `{Short(e)}` (only assignments, ++/--, deconstruction and calls)");
    }
  }

  int LocalSlot(IOperation target) => target switch {
    ILocalReferenceOperation l when !l.Local.IsRef => Slot(l.Local),
    IParameterReferenceOperation p when p.Parameter.RefKind == RefKind.None => Slot(p.Parameter),
    _ => throw R($"assignment target `{Short(target)}`")
  };

  // `(x, (y, z)) = e`: `e` is evaluated once, then the targets are assigned left to
  // right. A nested tuple target receives its element in a fresh temporary, which
  // is then deconstructed in turn (after the enclosing level's assignments, the
  // order C# assigns them in).
  string Deconstruct(IDeconstructionAssignmentOperation d) {
    var target = d.Target is IDeclarationExpressionOperation de ? de.Expression : d.Target;
    if (target is not ITupleOperation tt) throw R("deconstruction: the target must be a tuple of variables");
    return DeconstructInto(tt, d.Value.Type, Expr(d.Value));
  }

  string DeconstructInto(ITupleOperation tt, ITypeSymbol? valueType, string value) {
    if (valueType is not INamedTypeSymbol vt || !vt.IsTupleType || vt.TupleElements.Length != tt.Elements.Length)
      throw R("deconstruction: only of a value tuple of the same arity (no Deconstruct methods)");
    var xs = new List<string>();
    var nested = new List<string>();
    for (int i = 0; i < tt.Elements.Length; i++) {
      var el = tt.Elements[i] is IDeclarationExpressionOperation ed ? ed.Expression : tt.Elements[i];
      if (el is IDiscardOperation) { xs.Add("none"); continue; }
      if (el is ITupleOperation inner) {
        var tmp = FreshSlot();
        xs.Add($"(some {tmp})");
        nested.Add(DeconstructInto(inner, vt.TupleElements[i].Type, $"(.var {tmp})"));
        continue;
      }
      if (el is not (ILocalReferenceOperation or IParameterReferenceOperation)) throw R("deconstruction: only into locals, parameters, discards and nested tuples of these");
      if (!SameType(el.Type, vt.TupleElements[i].Type)) throw R($"deconstruction with an element conversion ({vt.TupleElements[i].Type} to {el.Type})");
      xs.Add($"(some {LocalSlot(el)})");
    }
    var head = $"(.deconstruct [{string.Join(", ", xs)}] {value})";
    return nested.Count == 0 ? head : $"(.block [{head}, {string.Join(", ", nested)}])";
  }

  string Cond(IOperation c) {
    if (TypeOf(c) != ST.Bool) throw R("condition not of type bool");
    return Expr(c);
  }

  // A value converted to `target` (the declared type of what receives it): the
  // operation's own conversions are explicit in the tree; this only checks that
  // nothing else is implied.
  string Value(IOperation v, ITypeSymbol target) {
    if (!SameType(v.Type, target))
      throw R($"implicit conversion of `{Short(v)}` from {v.Type} to {target}");
    SliceType(target, $"`{Short(v)}`");
    return Expr(v);
  }

  // ---------------------------------------------------------------- expressions
  static string? ArithOp(BinaryOperatorKind k) => k switch {
    BinaryOperatorKind.Add => ".add", BinaryOperatorKind.Subtract => ".sub", BinaryOperatorKind.Multiply => ".mul",
    BinaryOperatorKind.LessThan => ".lt", BinaryOperatorKind.LessThanOrEqual => ".le", BinaryOperatorKind.GreaterThan => ".gt",
    BinaryOperatorKind.GreaterThanOrEqual => ".ge", BinaryOperatorKind.Equals => ".eq", BinaryOperatorKind.NotEquals => ".ne",
    _ => null
  };

  string Const(IOperation op) {
    var v = op.ConstantValue.Value;
    switch (v) {
      case null: return "(.const .null)";
      case bool b: return $"(.const (.bool {(b ? "true" : "false")}))";
      case int i: return $"(.const (.int ({i})))";
      case long l: return $"(.const (.int ({l})))";
    }
    throw R($"constant `{Short(op)}` of type {v.GetType().Name}");
  }

  string Expr(IOperation op) {
    // A compile-time constant: the compiler's own folded value (exact; an overflowing
    // constant expression is a compile error, CS0220).
    if (op.ConstantValue.HasValue) {
      // Every part of a folded constant is of a slice type (a uint literal such as
      // 2147483648, a string comparison or a char are outside the slice even when the
      // folded value is not).
      foreach (var d in op.DescendantsAndSelf())
        if (d.Type != null) SliceType(d.Type, $"`{Short(d)}` in a constant expression");
        else if (!(d.ConstantValue.HasValue && d.ConstantValue.Value == null)) throw R($"untyped `{Short(d)}` in a constant expression");
      if (op.Type == null) {
        if (op.ConstantValue.Value != null) throw R($"constant `{Short(op)}` without a type");
        return "(.const .null)";
      }
      var t = TypeOf(op);
      if (t == ST.Bool && op.ConstantValue.Value is bool) return Const(op);
      if (t == ST.Int && op.ConstantValue.Value is int) return Const(op);
      if (t == ST.Long && op.ConstantValue.Value is long) return Const(op);
      if (Nullable(t) && op.ConstantValue.Value == null) return Const(op);
      throw R($"constant `{Short(op)}` of type {op.Type}");
    }
    switch (op) {
      case IParenthesizedOperation p: return Expr(p.Operand);
      case ILocalReferenceOperation l: SliceType(l.Type, l.Local.Name); return $"(.var {Slot(l.Local)})";
      case IParameterReferenceOperation p: SliceType(p.Type, p.Parameter.Name); return $"(.var {Slot(p.Parameter)})";
      case IConversionOperation cv: return Conversion(cv);
      case IBinaryOperation b: return Binary(b);
      case IUnaryOperation u: {
        if (u.OperatorMethod != null || u.IsChecked) throw R("user-defined or checked unary operator");
        var t = TypeOf(u);
        if (u.OperatorKind == UnaryOperatorKind.Not && t == ST.Bool && !u.IsLifted) return $"(.not {Expr(u.Operand)})";
        if (u.OperatorKind == UnaryOperatorKind.Minus && Integral(t) && !u.IsLifted && SameType(u.Operand.Type, u.Type))
          return $"(.neg {Width(t)} {Expr(u.Operand)})";
        if (u.OperatorKind == UnaryOperatorKind.Minus && Nullable(t) && u.IsLifted && SameType(u.Operand.Type, u.Type))
          return $"(.liftedNeg {Width(t)} {Expr(u.Operand)})";
        throw R($"unary operator {u.OperatorKind} on {u.Operand.Type}");
      }
      case IConditionalOperation c when c.Type != null: {
        TypeOf(c);
        if (c.WhenFalse == null || !SameType(c.WhenTrue.Type, c.Type) || !SameType(c.WhenFalse.Type, c.Type))
          throw R($"conditional expression with unconverted branches `{Short(c)}`");
        if (c.IsRef) throw R("ref conditional");
        return $"(.cond {Cond(c.Condition)} {Expr(c.WhenTrue)} {Expr(c.WhenFalse)})";
      }
      case ICoalesceOperation co: {
        var lt = TypeOf(co.Value);
        var rt = TypeOf(co);
        if (!Nullable(lt)) throw R($"?? on {co.Value.Type}: only on int? and long?");
        if (!SameType(co.WhenNull.Type, co.Type)) throw R("?? with an unconverted right operand");
        // The left operand's value converted to the result type: int to long, T to T? or identity:
        // none of them changes the value.
        var vc = co.ValueConversion;
        if (!(vc.IsIdentity || vc.IsNumeric && vc.IsImplicit || vc.IsNullable && vc.IsImplicit) || vc.IsUserDefined)
          throw R($"?? with a value conversion to {co.Type}");
        if (Width(lt) == ".i64" && Width(rt) == ".i32") throw R("?? narrowing");
        return $"(.coalesce {Expr(co.Value)} {Expr(co.WhenNull)})";
      }
      case IPropertyReferenceOperation pr: return Property(pr);
      case IFieldReferenceOperation fr: {
        if (fr.Field.ContainingType is INamedTypeSymbol ft && ft.IsTupleType && fr.Instance != null && !fr.Field.IsStatic) {
          var item = (fr.Field.CorrespondingTupleField ?? fr.Field).Name;
          var mk = Regex.Match(item, @"^Item([1-7])$");
          var k = mk.Success ? int.Parse(mk.Groups[1].Value) - 1 : -1;
          if (k >= ft.TupleElements.Length) k = -1;
          if (k < 0 || k >= MaxTupleArity) throw R($"tuple element `{Short(fr)}`");
          TypeOf(fr);
          return $"(.field {k} {Expr(fr.Instance)})";
        }
        throw R($"field reference `{Short(fr)}`: only tuple elements and int/long.MinValue/MaxValue");
      }
      case IInvocationOperation inv: return Invocation(inv, statement: false);
      case IObjectCreationOperation oc: return NewList(oc);
      case ITupleOperation tu: {
        TypeOf(tu);
        var ty = (INamedTypeSymbol)tu.Type!;
        if (tu.Elements.Length != ty.TupleElements.Length) throw R("tuple arity");
        for (int i = 0; i < tu.Elements.Length; i++)
          if (!SameType(tu.Elements[i].Type, ty.TupleElements[i].Type))
            throw R($"tuple element with an unconverted value `{Short(tu.Elements[i])}`");
        return $"(.tuple [{string.Join(", ", tu.Elements.Select(Expr))}])";
      }
      default:
        throw R($"expression outside the slice: {op.Kind} `{Short(op)}`");
    }
  }

  string Conversion(IConversionOperation cv) {
    if (cv.OperatorMethod != null || cv.Conversion.IsUserDefined) throw R("user-defined conversion");
    if (cv.IsChecked) throw R("checked conversion");
    if (cv.IsTryCast) throw R("as");
    var conv = cv.Conversion;
    var cconv = cv.GetConversion();   // the C#-specific classification
    var operand = cv.Operand;
    // A null literal converted to a nullable value type.
    if (operand.Type == null) {
      var tt = TypeOf(cv);
      if (operand.ConstantValue.HasValue && operand.ConstantValue.Value == null && Nullable(tt)) return "(.const .null)";
      throw R($"conversion of `{Short(operand)}` to {cv.Type}: only null to int? or long?");
    }
    // Target-typed conditional and tuple literal: the parts are converted already.
    if (cconv.IsConditionalExpression && operand is IConditionalOperation) { TypeOf(cv); return Expr(operand); }
    var to = TypeOf(cv);
    if (to == ST.Tuple) {
      if (conv.IsIdentity || SameType(operand.Type, cv.Type)) return Expr(operand);
      if (cconv.IsTupleLiteralConversion && operand is ITupleOperation tl) {
        var tt = (INamedTypeSymbol)cv.Type!;
        for (int i = 0; i < tl.Elements.Length; i++)
          if (!SameType(tl.Elements[i].Type, tt.TupleElements[i].Type)) throw R($"tuple literal element `{Short(tl.Elements[i])}` not converted");
        return Expr(operand);
      }
      throw R($"tuple conversion from {operand.Type} to {cv.Type}");
    }
    var from = TypeOf(operand);
    if (to == ST.List || to == ST.Bool) {
      if (SameType(operand.Type, cv.Type)) return Expr(operand);
      throw R($"conversion from {operand.Type} to {cv.Type}");
    }
    if (!(Integral(from) || Nullable(from)) || !(Integral(to) || Nullable(to)))
      throw R($"conversion from {operand.Type} to {cv.Type}");
    bool unwrap = Nullable(from) && !Nullable(to);
    bool narrow = Width(from) == ".i64" && Width(to) == ".i32";
    if (!unwrap && !narrow) return Expr(operand);   // int to long, T to T?, int? to long?: the value is unchanged
    if (conv.IsImplicit) throw R($"implicit narrowing or unwrapping conversion from {operand.Type} to {cv.Type}");
    return $"(.conv {(unwrap ? "true" : "false")} {(narrow ? "true" : "false")} {Expr(operand)})";
  }

  string Binary(IBinaryOperation b) {
    if (b.OperatorMethod != null || b.IsChecked || b.IsCompareText) throw R("user-defined or checked binary operator");
    var rt = TypeOf(b);
    if (b.OperatorKind is BinaryOperatorKind.ConditionalAnd or BinaryOperatorKind.ConditionalOr) {
      if (rt != ST.Bool || b.IsLifted || TypeOf(b.LeftOperand) != ST.Bool || TypeOf(b.RightOperand) != ST.Bool)
        throw R("&& and || only on bool");
      return $"({(b.OperatorKind == BinaryOperatorKind.ConditionalAnd ? ".and" : ".or")} {Expr(b.LeftOperand)} {Expr(b.RightOperand)})";
    }
    var op = ArithOp(b.OperatorKind) ?? throw R($"binary operator {b.OperatorKind}");
    var l = b.LeftOperand; var r = b.RightOperand;
    bool isEq = op is ".eq" or ".ne";
    // Reference equality of two lists (object ==).
    if (isEq && l is IConversionOperation lc && r is IConversionOperation rc && l.Type?.SpecialType == SpecialType.System_Object
        && r.Type?.SpecialType == SpecialType.System_Object && lc.Conversion.IsReference && rc.Conversion.IsReference && lc.Conversion.IsImplicit
        && rc.Conversion.IsImplicit && IsListLong(lc.Operand.Type) && IsListLong(rc.Operand.Type))
      return $"(.refEq {(op == ".eq" ? "true" : "false")} {Expr(lc.Operand)} {Expr(rc.Operand)})";
    // `n == null`, `null != n` on a nullable value type: the null literal is not converted.
    bool lNull = l.Type == null && l.ConstantValue.HasValue && l.ConstantValue.Value == null;
    bool rNull = r.Type == null && r.ConstantValue.HasValue && r.ConstantValue.Value == null;
    if (isEq && (lNull || rNull)) {
      var other = lNull ? r : l;
      if (lNull && rNull) throw R("null == null");
      var ot = TypeOf(other);
      if (!Nullable(ot)) throw R($"comparison of {other.Type} with null");
      return $"(.lifted {Width(ot)} {op} {Expr(l)} {Expr(r)})";
    }
    var lt = TypeOf(l); var rt2 = TypeOf(r);
    if (!SameType(l.Type, r.Type)) throw R($"binary operator on unconverted operands {l.Type} and {r.Type}");
    if (lt == ST.Bool && isEq && !b.IsLifted) return $"(.bin .i64 {op} {Expr(l)} {Expr(r)})";
    if (Integral(lt) && !b.IsLifted) {
      if (!isEq && op is ".add" or ".sub" or ".mul" && !SameType(b.Type, l.Type)) throw R("arithmetic result type");
      return $"(.bin {Width(lt)} {op} {Expr(l)} {Expr(r)})";
    }
    if (Nullable(lt) && b.IsLifted) return $"(.lifted {Width(lt)} {op} {Expr(l)} {Expr(r)})";
    throw R($"binary operator {b.OperatorKind} on {l.Type}");
  }

  static bool IsListIndexer(IPropertySymbol p) => p.IsIndexer && IsListLong(p.ContainingType);

  (string, string) Indexer(IPropertyReferenceOperation pr) {
    if (pr.Instance == null || !IsListLong(pr.Instance.Type) || pr.Arguments.Length != 1) throw R("indexer");
    var a = pr.Arguments[0];
    if (a.ArgumentKind != ArgumentKind.Explicit || a.Value.Type?.SpecialType != SpecialType.System_Int32) throw R("indexer argument");
    return (Expr(pr.Instance), Expr(a.Value));
  }

  string Property(IPropertyReferenceOperation pr) {
    var p = pr.Property;
    if (IsListIndexer(p)) { var (l, i) = Indexer(pr); return $"(.index {l} {i})"; }
    if (pr.Instance != null && IsListLong(p.ContainingType) && p.Name == "Count" && pr.Arguments.Length == 0)
      return $"(.count {Expr(pr.Instance)})";
    if (pr.Instance != null && p.ContainingType.OriginalDefinition.SpecialType == SpecialType.System_Nullable_T && pr.Arguments.Length == 0) {
      var t = TypeOf(pr.Instance);
      if (!Nullable(t)) throw R("nullable member");
      if (p.Name == "HasValue") return $"(.hasValue {Expr(pr.Instance)})";
      if (p.Name == "Value") return $"(.conv true false {Expr(pr.Instance)})";
    }
    throw R($"property `{Short(pr)}`: only List<long>.Count, the List<long> indexer, Nullable HasValue and Value");
  }

  string Args(IInvocationOperation inv) {
    var parts = new List<string>();
    for (int i = 0; i < inv.Arguments.Length; i++) {
      var a = inv.Arguments[i];
      if (a.ArgumentKind != ArgumentKind.Explicit || a.Parameter == null || a.Parameter.Ordinal != i || a.Parameter.RefKind != RefKind.None)
        throw R($"argument `{Short(a)}`: only positional value arguments");
      if (!a.InConversion.IsIdentity || !a.OutConversion.IsIdentity) throw R("argument conversion");
      parts.Add(Value(a.Value, a.Parameter.Type));
    }
    return string.Join(", ", parts);
  }

  string Invocation(IInvocationOperation inv, bool statement) {
    var m = inv.TargetMethod;
    if (m.IsGenericMethod || m.IsExtensionMethod || m.ReducedFrom != null) throw R($"call of {m.ToDisplayString()}: generic or extension method");
    // A static method of the program's class.
    if (SymbolEqualityComparer.Default.Equals(m.ContainingType, cls)) {
      if (!m.IsStatic || inv.Instance != null) throw R("instance call");
      if (m.ReturnsVoid && !statement) throw R("void call as a value");
      calls[current].Add(m.Name);
      return $"(.call \"{m.Name}\" [{Args(inv)}])";
    }
    var owner = m.ContainingType.ToDisplayString();
    if (owner == "System.Math" && (m.Name == "Min" || m.Name == "Max") && m.Parameters.Length == 2
        && m.Parameters.All(p => p.Type.SpecialType is SpecialType.System_Int32 or SpecialType.System_Int64)
        && SameType(m.Parameters[0].Type, m.Parameters[1].Type) && SameType(m.ReturnType, m.Parameters[0].Type)
        && m.ContainingAssembly.Name == "System.Runtime") {
      if (inv.Arguments.Length != 2) throw R("Math call");
      Args(inv);
      var a0 = Value(inv.Arguments[0].Value, m.Parameters[0].Type);
      var a1 = Value(inv.Arguments[1].Value, m.Parameters[1].Type);
      return $"(.minMax {(m.Name == "Min" ? "true" : "false")} {a0} {a1})";
    }
    if (IsListLong(m.ContainingType) && inv.Instance != null && !m.IsStatic) {
      var recv = Expr(inv.Instance);
      var ps = m.Parameters;
      if (m.Name == "GetRange" && ps.Length == 2 && ps.All(p => p.Type.SpecialType == SpecialType.System_Int32)) {
        Args(inv);
        return $"(.getRange {recv} {Value(inv.Arguments[0].Value, ps[0].Type)} {Value(inv.Arguments[1].Value, ps[1].Type)})";
      }
      if (m.Name == "Add" && ps.Length == 1 && ps[0].Type.SpecialType == SpecialType.System_Int64 && statement) {
        Args(inv);
        return $"(.add {recv} {Value(inv.Arguments[0].Value, ps[0].Type)})";
      }
      if (m.Name == "AddRange" && ps.Length == 1 && ps[0].Type.ToDisplayString() == "System.Collections.Generic.IEnumerable<long>" && statement) {
        var a = inv.Arguments[0];
        if (a.ArgumentKind != ArgumentKind.Explicit || a.Value is not IConversionOperation c || !c.Conversion.IsImplicit
            || !c.Conversion.IsReference || !IsListLong(c.Operand.Type))
          throw R("AddRange: only of a List<long>");
        return $"(.addRange {recv} {Expr(c.Operand)})";
      }
    }
    throw R($"call of {m.ToDisplayString()}: only the class's static methods, Math.Min/Max on int or long, List<long>.GetRange/Add/AddRange (as statements: Add, AddRange)");
  }

  string NewList(IObjectCreationOperation oc) {
    if (oc.Constructor == null || !IsListLong(oc.Type) || oc.Arguments.Length != 0)
      throw R($"object creation `{Short(oc)}`: only new List<long>() (optionally with a collection initializer)");
    var els = new List<string>();
    if (oc.Initializer != null) {
      if (oc.Initializer is not IObjectOrCollectionInitializerOperation init) throw R("initializer");
      foreach (var e in init.Initializers) {
        if (e is not IInvocationOperation add || add.TargetMethod.Name != "Add" || !IsListLong(add.TargetMethod.ContainingType)
            || add.Instance is not IInstanceReferenceOperation { ReferenceKind: InstanceReferenceKind.ImplicitReceiver }
            || add.Arguments.Length != 1 || add.TargetMethod.IsExtensionMethod || add.TargetMethod.Parameters[0].Type.SpecialType != SpecialType.System_Int64)
          throw R("collection initializer: only elements of type long");
        els.Add(Value(add.Arguments[0].Value, add.TargetMethod.Parameters[0].Type));
      }
    }
    return $"(.newList [{string.Join(", ", els)}])";
  }
}
