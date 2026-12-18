// The TypeScript tree and parameter types of a checked project, for ts2lhl.py,
// through the pinned TypeScript 7.0.2's typed API (`typescript/unstable/sync`),
// served by the pinned native tsc binary (Languages/TypeScript/oracle.toml).
//
//     node ts_dump.mjs TS_DIR TSC_BINARY PROJECT_DIR MAX_DEPTH [--depth-only]
//
// --depth-only: only the parse tree's depth bound, before the tsc gate (tsc's own
// checking time is superlinear in nesting: a 3200-deep ?: chain takes 68 s);
// prints {deep: line} or {ok: true}, no diagnostics, no type queries.
//
// PROJECT_DIR holds tsconfig.json and prog.ts (written by ts2lhl.py after the
// `tsc -p --noEmit` gate passed). Prints JSON on stdout:
//   nodes:  every node forEachChild reaches from the SourceFile, in pre-order,
//           as {k: SyntaxKind value, p: parent index, d: depth, line, ...}; the
//           walk is iterative (no JavaScript recursion limit). Extra fields:
//           Identifier `text` (its name) and `raw` (its source text); Parameter `q` (?), `dots` (...), `init`;
//           VariableDeclaration `excl` (!); FunctionDeclaration `name`, `body`;
//           TypeReference `targs`; LiteralType `lit` (the literal's kind).
//   params: [top-level function name, per parameter the kinds of its checker type]
//           (undef, null, bool, num, arr), or a string "?<type>" if a part of
//           the type has no kind in the slice.
//   anys:   indices of nodes whose checker type contains `any` (identifiers,
//           binding and parameter names included, and expressions).
//   kinds:  SyntaxKind value -> its first name (the enum of the pinned package).
//   diagnostics: the API's syntactic + semantic diagnostic count (the CLI gate
//           decides; this is a second check).
// If a node lies deeper than MAX_DEPTH, the output is only {deep: line}: no type
// queries run (their cost grows with nesting: a 5000-deep && chain took > 200 s).
// If the tree has an empty tuple type `[]`, the output is only {emptyTuple: line}:
// no type queries run (the pinned API's getTypeAtLocation panics on values of that
// type: "checker.TypeData is *checker.TypeReference, not *checker.TupleType").
// Exit 2: a setup error (wrong package, bad arguments); any other failure after
// the API started (a panic of the native server) is reported by ts2lhl.py as a
// rejection of the program.
import fs from "node:fs";
import path from "node:path";

const [tsDir, tscBin, proj, maxDepthArg, mode] = process.argv.slice(2);
const depthOnly = mode === "--depth-only";
const maxDepth = Number(maxDepthArg);
if (!Number.isInteger(maxDepth) || maxDepth < 1) {
  process.stderr.write(`ts_dump: bad MAX_DEPTH ${maxDepthArg}\n`);
  process.exit(2);
}
const pkg = JSON.parse(fs.readFileSync(path.join(tsDir, "node_modules", "typescript", "package.json"), "utf8"));
if (pkg.version !== "7.0.2" || pkg.gitHead !== "2bd066d87f5bafd315be9f40889d0a60b9e58e0b") {
  process.stderr.write(`ts_dump: typescript ${pkg.version} ${pkg.gitHead} is not the pinned 7.0.2\n`);
  process.exit(2);
}
const base = path.join(tsDir, "node_modules", "typescript", "dist");
const { API, TypeFlags } = await import(path.join(base, "api", "sync", "api.js"));
const { SyntaxKind } = await import(path.join(base, "ast", "index.js"));

const api = new API({ cwd: proj, tsserverPath: tscBin });
function main() {
  const project = api.updateSnapshot({ openProject: path.join(proj, "tsconfig.json") }).getProjects()[0];
  const program = project.program;
  const ck = project.checker;
  const file = program.getSourceFile(path.join(proj, "prog.ts"));
  if (depthOnly) {
    const st = [[file, 0]];
    while (st.length) {
      const [n, d] = st.pop();
      if (d > maxDepth) {
        process.stdout.write(JSON.stringify({ deep: file.getLineAndCharacterOfPosition(n.getStart(file)).line + 1 }));
        return;
      }
      n.forEachChild((c) => { st.push([c, d + 1]); });
    }
    process.stdout.write(JSON.stringify({ ok: true }));
    return;
  }
  const diagnostics = program.getSyntacticDiagnostics().length + program.getSemanticDiagnostics().length;

  const nodes = [];
  const params = [];   // [function name, Parameter node]
  const fnames = [];   // top-level function names
  const typed = [];    // [index, node] whose type is checked for `any`
  const TYPED = new Set([SyntaxKind.Identifier, SyntaxKind.ArrayLiteralExpression, SyntaxKind.PropertyAccessExpression,
    SyntaxKind.ElementAccessExpression, SyntaxKind.CallExpression, SyntaxKind.NewExpression,
    SyntaxKind.ParenthesizedExpression, SyntaxKind.PrefixUnaryExpression, SyntaxKind.PostfixUnaryExpression,
    SyntaxKind.BinaryExpression, SyntaxKind.ConditionalExpression, SyntaxKind.SpreadElement]);
  // Identifiers that name a function, a type, a tuple member or a label, or a property after `.`: no value
  // type of their own. (Binding names, parameter names and every other
  // identifier are checked: a declaration node's own type is not its binding's.)
  function untypedIdent(n) {
    const p = n.parent;
    if (!p) return true;
    switch (p.kind) {
      case SyntaxKind.TypeReference: case SyntaxKind.TypeAliasDeclaration:
      case SyntaxKind.FunctionDeclaration: case SyntaxKind.LabeledStatement: case SyntaxKind.NamedTupleMember:
      case SyntaxKind.BreakStatement: case SyntaxKind.ContinueStatement:
        return true;
      case SyntaxKind.PropertyAccessExpression: return p.name === n || (p.name && p.name.pos === n.pos && p.name.end === n.end);
    }
    return false;
  }
  let deep = null;
  let emptyTuple = null;
  const stack = [[file, -1, 0]];
  while (stack.length) {
    const [n, p, d] = stack.pop();
    const o = { k: n.kind, p, d, line: file.getLineAndCharacterOfPosition(n.getStart(file)).line + 1 };
    if (d > maxDepth) { deep = o.line; break; }
    if (n.kind === SyntaxKind.TupleType && n.elements.length === 0 && emptyTuple === null) emptyTuple = o.line;
    const me = nodes.length;
    nodes.push(o);
    switch (n.kind) {
      case SyntaxKind.Identifier: o.text = n.text; o.raw = file.text.substring(n.getStart(file), n.end); break;
      case SyntaxKind.Parameter:
        o.q = n.questionToken !== undefined; o.dots = n.dotDotDotToken !== undefined;
        o.init = n.initializer !== undefined;
        break;
      case SyntaxKind.VariableDeclaration: o.excl = n.exclamationToken !== undefined; break;
      case SyntaxKind.FunctionDeclaration:
        o.name = n.name ? n.name.text : null; o.body = n.body !== undefined;
        // Top-level functions only (js2lhl rejects nested ones).
        if (p === 0) { fnames.push(o.name); for (const q of n.parameters) params.push([o.name, q]); }
        break;
      case SyntaxKind.TypeReference:
      case SyntaxKind.CallExpression:
      case SyntaxKind.NewExpression:
        o.targs = n.typeArguments !== undefined && n.typeArguments !== null && n.typeArguments.length > 0; break;
      case SyntaxKind.VariableDeclarationList: o.flags = n.flags; break;
      case SyntaxKind.LiteralType: o.lit = n.literal.kind; break;
    }
    if (TYPED.has(n.kind) && !(n.kind === SyntaxKind.Identifier && untypedIdent(n))) typed.push([me, n]);
    const kids = [];
    n.forEachChild((c) => { kids.push(c); });
    for (let i = kids.length - 1; i >= 0; i--) stack.push([kids[i], me, d + 1]);
  }

  if (deep !== null) {
    process.stdout.write(JSON.stringify({ deep }));
    return;
  }
  if (emptyTuple !== null) {
    process.stdout.write(JSON.stringify({ emptyTuple }));
    return;
  }
  function kinds(t) {
    if (t.flags & TypeFlags.Union) return t.getTypes().flatMap(kinds);
    if (t.flags & (TypeFlags.Number | TypeFlags.NumberLiteral)) return ["num"];
    if (t.flags & (TypeFlags.Boolean | TypeFlags.BooleanLiteral)) return ["bool"];
    if (t.flags & TypeFlags.Null) return ["null"];
    if (t.flags & TypeFlags.Undefined) return ["undef"];
    if ((t.flags & TypeFlags.Object) && (ck.isArrayType(t) || ck.isTupleType(t))) return ["arr"];
    return ["?" + ck.typeToString(t)];
  }
  // A Map, emitted as [name, kinds] pairs: function names such as __proto__ or
  // constructor must not touch an object's prototype.
  const out = new Map();
  for (const f of fnames) out.set(f, []);
  const types = params.length ? ck.getTypeAtLocation(params.map(([, q]) => q)) : [];
  params.forEach(([f, q], i) => {
    const t = types[i];
    const ks = t ? [...new Set(kinds(t))].sort() : ["?no type"];
    const bad = ks.find((k) => k.startsWith("?"));
    out.get(f).push(bad ?? ks);
  });
  function hasAny(t, depth) {
    if (!t || depth > 20) return true;
    if (t.flags & TypeFlags.Any) return true;
    if (t.flags & TypeFlags.Union) return t.getTypes().some((u) => hasAny(u, depth + 1));
    if ((t.flags & TypeFlags.Object) && (ck.isArrayType(t) || ck.isTupleType(t))) {
      return ck.getTypeArguments(t).some((u) => hasAny(u, depth + 1));
    }
    return false;
  }
  const ttypes = typed.length ? ck.getTypeAtLocation(typed.map(([, n]) => n)) : [];
  const anys = typed.filter((_, i) => hasAny(ttypes[i], 0)).map(([i]) => i);
  const kindNames = {};
  for (const name of Object.keys(SyntaxKind)) {
    if (!isNaN(+name)) continue;
    if (!(SyntaxKind[name] in kindNames)) kindNames[SyntaxKind[name]] = name;
  }
  process.stdout.write(JSON.stringify({ nodes, params: [...out], anys, kinds: kindNames, diagnostics }));
}
try {
  main();
} finally {
  api.close();
}
