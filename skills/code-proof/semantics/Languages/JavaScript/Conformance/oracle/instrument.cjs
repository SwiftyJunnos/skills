"use strict";
// The oracle's copy of a program: the program text with every Number result of
// `+` and `-` passed through `__lhl_num`, which returns a safe integer (or any
// non-Number) unchanged and throws the marker `{__lhlRange: true}` for a Number beyond
// 2^53 - 1 (or a non-integer). oracle.cjs prints that marker as `RANGE`, the
// interpreter's outcome for the same first unsafe result (`Js.mkNum`), so a case
// that leaves the safe integers is compared on both sides, never dropped.
//
//     node instrument.cjs ACORN_DIR PROGRAM.js > prog.cjs
//
// Rewrites (only on programs js2lhl.py accepted, where these are the only forms):
//   a + b, a - b          ->  __lhl_num(a + b), __lhl_num(a - b)
//   x += e, x -= e        ->  x = __lhl_num(x + (e)), x = __lhl_num(x - (e))
//   x++, ++x, x--, --x    ->  x = __lhl_num(x + 1), x = __lhl_num(x - 1)
// Each preserves the evaluation order on the slice's values (x is a plain binding,
// read before e; the update forms occur only in statement or `for` update
// position, where their value is unused) and the result on safe integers.
// The helper is appended after the program (function declarations hoist; it is
// initialised before any exported function is called).
const fs = require("fs");
const path = require("path");

const [acornDir, file] = process.argv.slice(2);
const acorn = require(path.join(acornDir, "node_modules", "acorn"));
const src = fs.readFileSync(file, "utf8");
const ast = acorn.parse(src, { ecmaVersion: 2025, sourceType: "script" });

// Insertions by position; at one position, closers (inner first) precede
// openers (outer first). Replacements: an operator token (`+=`, `-=`) or a whole
// update expression around a plain name; no insertion falls strictly inside one.
const tokens = [...acorn.tokenizer(src, { ecmaVersion: 2025 })];
const at = new Map();
function insert(pos, closer, size, text) {
  if (!at.has(pos)) at.set(pos, []);
  at.get(pos).push({ closer, size, text });
}
const replaces = [];
function wrap(n) {
  insert(n.start, false, n.end - n.start, "__lhl_num(");
  insert(n.end, true, n.end - n.start, ")");
}
function visit(n) {
  if (Array.isArray(n)) { n.forEach(visit); return; }
  if (n === null || typeof n !== "object" || typeof n.type !== "string") return;
  if (n.type === "BinaryExpression" && (n.operator === "+" || n.operator === "-")) wrap(n);
  if (n.type === "AssignmentExpression" && (n.operator === "+=" || n.operator === "-=")) {
    const x = n.left.name;
    const op = tokens.find((t) => t.start >= n.left.end && t.value === n.operator);
    replaces.push([op.start, op.end, `= __lhl_num(${x} ${n.operator[0]} (`]);
    insert(n.end, true, n.end - n.start, "))");
  }
  if (n.type === "UpdateExpression") {
    const x = n.argument.name;
    replaces.push([n.start, n.end, `${x} = __lhl_num(${x} ${n.operator[0]} 1)`]);
    return;
  }
  for (const k of Object.keys(n)) if (k !== "type") visit(n[k]);
}
visit(ast);

const edits = replaces.map(([s, e, t]) => ({ s, e, t }));
for (const [pos, xs] of at) {
  const closers = xs.filter((x) => x.closer).sort((a, b) => a.size - b.size);
  const openers = xs.filter((x) => !x.closer).sort((a, b) => b.size - a.size);
  edits.push({ s: pos, e: pos, t: closers.concat(openers).map((x) => x.text).join("") });
}
// From the end backwards; at one position an insertion is applied after (so lands
// before) a replacement starting there, and a replacement ending there first.
edits.sort((a, b) => b.s - a.s || (b.e - b.s) - (a.e - a.s));
let out = src;
for (const ed of edits) out = out.slice(0, ed.s) + ed.t + out.slice(ed.e);
// The helper names no binding a program can declare (no Number, Error, class):
// only operators and an object literal, so a program declaring `function Number`
// cannot change it. js2lhl.py also rejects declarations of global names and of
// `__lhl*` names.
out += `
;function __lhl_num(r) {
  if (typeof r === "number" && (r !== r || r > 9007199254740991 || r < -9007199254740991 || r % 1 !== 0)) {
    throw { __lhlRange: true };
  }
  return r;
}
`;
process.stdout.write(out);
