"use strict";
// Control flow and truthiness: for loops with break/continue (the update runs
// after continue), while, nested loops, && || ! and ?: on every value kind.

function sumTo(n) {
  let s = 0;
  for (let i = 1; i <= n; i++) {
    s += i;
  }
  return s;
}

function skipOdd(n) {
  const out = [];
  for (let i = 0; i < n; i = i + 1) {
    if (i > 7) {
      break;
    }
    if (i === 1 || i === 3 || i === 5) {
      continue;
    }
    out.push(i);
  }
  return out;
}

function countdown(n) {
  const out = [];
  let k = n;
  while (k > 0) {
    out.push(k);
    k--;
  }
  return out;
}

function grid(n) {
  const out = [];
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (j > i) {
        break;
      }
      out.push([i, j]);
    }
  }
  return out;
}

function forNoParts(n) {
  let i = 0;
  for (;;) {
    if (i >= n) {
      break;
    }
    i += 2;
  }
  return i;
}

function forOuterInit(n) {
  let i;
  const out = [];
  for (i = n; i > 0; i -= 3) {
    out.push(i);
  }
  return [i, out];
}

function truth(v) {
  return [!v, !!v, v ? 1 : 0];
}

function and(a, b) {
  return a && b;
}

function or(a, b) {
  return a || b;
}

function shortCircuit(xs) {
  const r1 = xs.length > 0 && xs[0] === 1;
  const r2 = xs.length === 0 || xs[0] === 2;
  return [r1, r2];
}

function cmp(a, b) {
  return [a < b, a <= b, a > b, a >= b, a === b, a !== b];
}

function strictEq(a, b) {
  return [a === b, a !== b];
}

// lhl-case: sumTo [0]
// lhl-case: sumTo [10]
// lhl-case: sumTo [1000]
// lhl-case: skipOdd [12]
// lhl-case: countdown [4]
// lhl-case: grid [3]
// lhl-case: forNoParts [5]
// lhl-case: forOuterInit [10]
// lhl-case: truth [0]
// lhl-case: truth [-3]
// lhl-case: truth [null]
// lhl-case: truth [{"undefined": true}]
// lhl-case: truth [[]]
// lhl-case: truth [false]
// lhl-case: truth [true]
// lhl-case: and [0, 5]
// lhl-case: and [[], 5]
// lhl-case: and [null, 5]
// lhl-case: and [1, null]
// lhl-case: or [0, [1]]
// lhl-case: or [{"undefined": true}, null]
// lhl-case: or [2, 5]
// lhl-case: shortCircuit [[]]
// lhl-case: shortCircuit [[1]]
// lhl-case: shortCircuit [[2]]
// lhl-case: cmp [1, 2]
// lhl-case: cmp [2, 2]
// lhl-case: cmp [-9007199254740991, 9007199254740991]
// lhl-case: strictEq [null, {"undefined": true}]
// lhl-case: strictEq [null, null]
// lhl-case: strictEq [0, false]
// lhl-case: strictEq [1, true]
// lhl-case: strictEq [[], []]
// lhl-case: strictEq [true, true]
// lhl-case: strictEq [{"undefined": true}, {"undefined": true}]
