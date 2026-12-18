"use strict";
// Errors: throw of each modelled class, TypeError and ReferenceError from the
// runtime, and their order against argument evaluation and earlier effects.

function check(n) {
  if (n < 1) {
    throw new RangeError("n must be >= 1");
  }
  if (n > 100) {
    throw new TypeError("n too large");
  }
  if (n === 50) {
    throw new Error();
  }
  return n;
}

function after(xs, n) {
  xs.push(1);
  check(n);
  xs.push(2);
  return xs;
}

function effectsThenThrow(xs, n) {
  const ys = xs;
  ys.push(n);
  if (n < 0) {
    throw new RangeError("negative");
  }
  return ys.length;
}

function argOrder(v, n) {
  return v.push(check(n));
}

function memberOrder(v, n) {
  return v[check(n)];
}

function sliceRecvFirst(v, n) {
  return v.slice(check(n));
}

function spreadOrder(xs, v, n) {
  return xs.push(...v, check(n));
}

function catchless(a) {
  const r = [];
  r.push(check(a));
  r.push(check(a + 1));
  return r;
}

function deepThrow(n) {
  return [check(n), 0];
}

function tdzThrow(a) {
  if (a) {
    return later + 1;
  }
  const later = 2;
  return later;
}

// lhl-case: check [5]
// lhl-case: check [0]
// lhl-case: check [-1]
// lhl-case: check [101]
// lhl-case: check [50]
// lhl-case: after [[], 1]
// lhl-case: after [[], 0]
// lhl-case: effectsThenThrow [[], 3]
// lhl-case: effectsThenThrow [[], -3]
// lhl-case: argOrder [5, 3]
// lhl-case: argOrder [5, 0]
// lhl-case: argOrder [null, 0]
// lhl-case: argOrder [[], 0]
// lhl-case: argOrder [[], 3]
// lhl-case: memberOrder [[7, 8], 1]
// lhl-case: sliceRecvFirst [{"undefined": true}, 0]
// lhl-case: sliceRecvFirst [3, 0]
// lhl-case: sliceRecvFirst [3, 1]
// lhl-case: sliceRecvFirst [[1, 2], 1]
// lhl-case: spreadOrder [[], 5, 0]
// lhl-case: spreadOrder [[], null, 1]
// lhl-case: spreadOrder [[], [1], 0]
// lhl-case: spreadOrder [[], [1], 2]
// lhl-case: catchless [99]
// lhl-case: catchless [100]
// lhl-case: deepThrow [0]
// lhl-case: tdzThrow [true]
// lhl-case: tdzThrow [false]
