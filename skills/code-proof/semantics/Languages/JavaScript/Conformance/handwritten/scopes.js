"use strict";
// Block scoping: TDZ reads and writes (ReferenceError), shadowing in inner
// blocks, re-entry of a block in a loop (its bindings start uninitialised),
// missing and extra arguments, const destructuring with too few elements.

function tdzRead(a) {
  if (a) {
    return b;
  }
  const b = 1;
  return b;
}

function tdzWrite(a) {
  if (a) {
    c = 2;
  }
  let c = 1;
  return c;
}

function shadow(a) {
  let x = 1;
  {
    let x = a;
    x = x + 1;
  }
  return x;
}

function innerSees(a) {
  let x = a;
  {
    x = x + 10;
  }
  return x;
}

function tdzInner(a) {
  let x = a;
  {
    x = x + 1;
    let y = x;
    if (a > 5) {
      return z;
    }
    const z = y;
  }
  return x;
}

function reentry(n) {
  let out = [];
  let i = 0;
  while (i < n) {
    if (i > 0) {
      out.push(seen);
    }
    let seen = i;
    i = i + 1;
  }
  return out;
}

function letUndefined() {
  let u;
  return [u, u === undefined];
}

function arity(a, b, c) {
  return [a, b, c];
}

function callArity() {
  return [arity(1), arity(1, 2, 3, 4), arity()];
}

function unpack(xs) {
  const [p, q] = xs;
  return [q, p];
}

function swap(a, b) {
  let x = a;
  let y = b;
  [x, y] = [y, x];
  return [x, y];
}

function noReturn(a) {
  a.push(1);
}

function emptyReturn(a) {
  if (a) {
    return;
  }
  return 1;
}

// lhl-case: tdzRead [true]
// lhl-case: tdzRead [false]
// lhl-case: tdzWrite [1]
// lhl-case: tdzWrite [0]
// lhl-case: shadow [5]
// lhl-case: innerSees [5]
// lhl-case: tdzInner [3]
// lhl-case: tdzInner [7]
// lhl-case: reentry [0]
// lhl-case: reentry [3]
// lhl-case: letUndefined []
// lhl-case: arity [1, 2, 3]
// lhl-case: callArity []
// lhl-case: unpack [[1, 2]]
// lhl-case: unpack [[1]]
// lhl-case: unpack [[1, 2, 3]]
// lhl-case: unpack [[]]
// lhl-case: unpack [null]
// lhl-case: unpack [4]
// lhl-case: unpack [{"undefined": true}]
// lhl-case: swap [1, 2]
// lhl-case: noReturn [[]]
// lhl-case: emptyReturn [true]
// lhl-case: emptyReturn [null]
