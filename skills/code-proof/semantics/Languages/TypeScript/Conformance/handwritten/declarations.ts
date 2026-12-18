// Declarations found from syntax: the oracle's export line names exactly the
// top-level function declarations of the emitted program (decls.cjs, Acorn),
// never what a text search would find. A commented-out
// function ghost(x: number): number { return x; }
// is not a function; the names inside the error string and the type alias are
// not either; `function` in a type position neither.
type function_shape = [number, number];

function realOne(x: number): function_shape {
  if (x < 0) {
    throw new RangeError("function fake(x) { return x; }");
  }
  return [x, x + 1];
}

/* function blockGhost(): number { return 0; } */
function real_two(): number {
  return realOne(1)[0] === 1 ? 2 : 0;
}

// lhl-case: realOne [3]
// lhl-case: realOne [-1]
// lhl-case: real_two []
