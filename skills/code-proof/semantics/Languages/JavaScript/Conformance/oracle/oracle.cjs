"use strict";
// The JavaScript oracle: run calls of a program's functions under the pinned Node
// (Languages/JavaScript/oracle.toml) and print each outcome canonically, one per
// line, as tools/Harness/JavaScript.lean renders the interpreter's.
//
//     node oracle.cjs PROGRAM.cjs CASES.json     (CASES.json: [[func, [args...]], ...])
//
// PROGRAM.cjs is the program followed by a `module.exports` line naming the
// called functions (written by hooks.py into a fresh directory, no package.json
// around it). It is loaded afresh for every case. An argument is a JSON value:
// arrays, safe integers, booleans, null, and {"undefined": true} for undefined.
// A case's outcome is `OK <value>`, `EXC <constructor name>` for a value thrown
// out of the call, or `RANGE` when the call computed a Number beyond the safe
// integers (the marker `{__lhlRange: true}` thrown by the instrumentation, instrument.cjs); rendering the value happens outside the call, and its failure
// (a value outside the slice) is the oracle's own error.
const fs = require("fs");
const nodePath = require("path");

const PIN_VERSION = "v24.21.0";

function check() {
  if (process.version !== PIN_VERSION) {
    throw new Error(`oracle.cjs: node ${process.version} is not the pinned ${PIN_VERSION}`);
  }
  const extra = Object.keys(process.env).filter((k) => k.startsWith("NODE_") && k !== "NODE_OPTIONS");
  if (extra.length > 0 || process.env.NODE_OPTIONS !== "") {
    throw new Error(`oracle.cjs: environment outside oracle.toml env: ${JSON.stringify(process.env)}`);
  }
}

function arg(v) {
  if (Array.isArray(v)) return v.map(arg);
  if (v !== null && typeof v === "object") {
    if (Object.keys(v).length === 1 && v.undefined === true) return undefined;
    throw new Error(`oracle.cjs: argument outside the slice: ${JSON.stringify(v)}`);
  }
  if (typeof v === "number" && !Number.isSafeInteger(v)) {
    throw new Error(`oracle.cjs: number argument outside the safe integers: ${v}`);
  }
  return v;
}

function render(v) {
  if (v === undefined) return "undefined";
  if (v === null) return "null";
  if (typeof v === "boolean") return v ? "true" : "false";
  // Integers print in full (-0 prints as 0); a result beyond the safe integers is
  // the interpreter's RANGE, dropped by hooks.undecided, so its text never matters.
  if (typeof v === "number" && Number.isInteger(v)) return BigInt(v).toString();
  if (Array.isArray(v)) {
    const parts = [];
    for (let i = 0; i < v.length; i++) {
      if (!(i in v)) throw new Error("oracle.cjs: array with a hole");
      parts.push(render(v[i]));
    }
    return "[" + parts.join(",") + "]";
  }
  throw new Error(`oracle.cjs: value outside the slice: ${typeof v}`);
}

function outcome(path, func, args) {
  const resolved = require.resolve(nodePath.resolve(path));
  delete require.cache[resolved];
  const mod = require(resolved);
  let v;
  try {
    v = mod[func](...args);
  } catch (e) {
    if (e !== null && typeof e === "object" && Object.getPrototypeOf(e) === Object.prototype && e.__lhlRange === true) {
      return "RANGE";
    }
    const name = e !== null && (typeof e === "object" || typeof e === "function") &&
      e.constructor ? e.constructor.name : "value:" + typeof e;
    return "EXC " + name;
  }
  return "OK " + render(v);
}

function main() {
  check();
  const [path, casesPath] = process.argv.slice(2);
  const cases = JSON.parse(fs.readFileSync(casesPath, "utf8"));
  const out = [];
  for (const [func, args] of cases) out.push(outcome(path, func, args.map(arg)));
  process.stdout.write(out.join("\n") + "\n");
}

main();
