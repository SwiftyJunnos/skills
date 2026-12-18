"use strict";
// Safe integers: + and - up to 2^53 - 1 exactly, negation, Math.min, and results
// leaving the safe range (RANGE in the interpreter, dropped against Node's rounded
// double; the cases at the limit itself agree).

function add(a, b) {
  return a + b;
}

function sub(a, b) {
  return a - b;
}

function neg(a) {
  return -a;
}

function negZero(a) {
  const z = -a;
  return [z, z === 0, z < 0, Math.min(z, 0), [z].slice(z)];
}

function min3(a, b, c) {
  return Math.min(a, b, c);
}

function min1(a) {
  return Math.min(a);
}

function nearMax() {
  const m = 9007199254740991;
  return [m, m - 1, -m, m - m, m + -m];
}

function climb(start, steps) {
  let x = start;
  for (let i = 0; i < steps; i++) {
    x += 1;
  }
  return x;
}

function decr(a) {
  let x = a;
  x--;
  x -= 2;
  return x;
}

// lhl-case: add [2, 3]
// lhl-case: add [-7, 3]
// lhl-case: add [9007199254740990, 1]
// lhl-case: add [9007199254740991, 0]
// lhl-case: add [9007199254740991, 1]
// lhl-case: add [9007199254740991, 9007199254740991]
// lhl-case: add [-9007199254740991, -1]
// lhl-case: add [4503599627370496, 4503599627370495]
// lhl-case: sub [-9007199254740990, 1]
// lhl-case: sub [-9007199254740991, 1]
// lhl-case: sub [0, 9007199254740991]
// lhl-case: sub [5, 5]
// lhl-case: neg [9007199254740991]
// lhl-case: neg [-4]
// lhl-case: negZero [0]
// lhl-case: min3 [3, -1, 2]
// lhl-case: min3 [-9007199254740991, 9007199254740991, 0]
// lhl-case: min3 [2, 2, 2]
// lhl-case: min1 [7]
// lhl-case: nearMax []
// lhl-case: climb [9007199254740989, 2]
// lhl-case: climb [9007199254740989, 3]
// lhl-case: climb [0, 500]
// lhl-case: decr [0]
// lhl-case: decr [-9007199254740988]
// lhl-case: decr [-9007199254740989]
