"use strict";
// Parse a JavaScript file with the pinned Acorn (Languages/JavaScript/oracle.toml,
// `acorn`) and print its ESTree as JSON on stdout, for js2lhl.py.
//
//     node acorn_dump.cjs ACORN_DIR FILE
//
// Options: ecmaVersion 2025, sourceType "script" (the oracle runs the program as a
// CommonJS script; strictness comes from the file's own "use strict" directive,
// which js2lhl.py requires). Literal values that JSON cannot carry are replaced:
// a BigInt or RegExp literal's `value` becomes null (its `bigint`/`regex` field
// stays, and js2lhl.py rejects both); numbers keep their `raw` text, which
// js2lhl.py reads instead of `value` (Infinity, from 1e999 or a 400-digit
// literal, would be JSON null); every Literal carries `kind` (below). A parse error exits 3 with `REJECT <msg>`.
const fs = require("fs");
const path = require("path");

const [acornDir, file] = process.argv.slice(2);
const acorn = require(path.join(acornDir, "node_modules", "acorn"));
const pkg = require(path.join(acornDir, "node_modules", "acorn", "package.json"));
if (pkg.version !== "8.19.0") {
  process.stderr.write(`acorn_dump: acorn ${pkg.version} is not the pinned 8.19.0\n`);
  process.exit(1);
}
const src = fs.readFileSync(file, "utf8");
let ast;
try {
  ast = acorn.parse(src, { ecmaVersion: 2025, sourceType: "script", locations: true });
} catch (e) {
  if (e instanceof SyntaxError) {
    process.stderr.write("REJECT acorn: " + e.message + "\n");
    process.exit(3);
  }
  throw e;
}
// Every Literal gets `kind`: typeof its value ("null" for null, "regex",
// "bigint"), computed before JSON, which turns Infinity and NaN into null.
(function mark(n) {
  if (Array.isArray(n)) { n.forEach(mark); return; }
  if (n === null || typeof n !== "object") return;
  if (n.type === "Literal") {
    n.kind = n.regex ? "regex" : n.bigint !== undefined ? "bigint" : n.value === null ? "null" : typeof n.value;
  }
  for (const k of Object.keys(n)) if (k !== "loc") mark(n[k]);
})(ast);
// The global names of the pinned Node (`globalThis`'s own properties, in the
// oracle's environment): js2lhl.py reserves them all, so a program cannot
// redeclare a builtin the semantics or the oracle's instrumentation relies on.
ast.lhlGlobals = Object.getOwnPropertyNames(globalThis);
process.stdout.write(JSON.stringify(ast, (k, v) => {
  if (k === "start" || k === "end") return undefined;
  if (k === "loc") return v ? { line: v.start.line } : v;
  if (typeof v === "bigint" || v instanceof RegExp) return null;
  return v;
}));
