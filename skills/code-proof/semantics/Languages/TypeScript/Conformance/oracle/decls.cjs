"use strict";
// The functions a program declares, from its syntax: the names of the top-level
// FunctionDeclarations of tsc's emitted JavaScript, parsed by the pinned Acorn
// (Languages/JavaScript/oracle.toml, `acorn`). hooks.py refuses a case naming
// anything else (the oracle's CommonJS wrapper would otherwise export `require`,
// `module` or a global under that name).
//
//     node decls.cjs ACORN_DIR PROGRAM.js     -> JSON array of names on stdout
const fs = require("fs");
const path = require("path");

const [acornDir, file] = process.argv.slice(2);
const pkg = require(path.join(acornDir, "node_modules", "acorn", "package.json"));
if (pkg.version !== "8.19.0") {
  process.stderr.write(`decls: acorn ${pkg.version} is not the pinned 8.19.0\n`);
  process.exit(1);
}
const acorn = require(path.join(acornDir, "node_modules", "acorn"));
const ast = acorn.parse(fs.readFileSync(file, "utf8"), { ecmaVersion: 2025, sourceType: "script" });
const names = ast.body.filter((s) => s.type === "FunctionDeclaration").map((s) => s.id.name);
process.stdout.write(JSON.stringify(names));
