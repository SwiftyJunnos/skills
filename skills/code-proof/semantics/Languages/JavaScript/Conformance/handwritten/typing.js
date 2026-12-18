"use strict";
// Static types: narrowing of null/undefined by === and !== in if, while, ?:,
// && and ||; copies keep the parameter's demand; results typed through calls and
// array literals (destructuring a returned pair).

function orZero(x) {
  if (x === null) {
    return 0;
  }
  return x + 1;
}

function defaulted(x) {
  const y = x === undefined ? 5 : x;
  return y - 1;
}

function guardAnd(x) {
  return x !== null && x < 3;
}

function guardOr(x) {
  return x === undefined || x > 3;
}

function copyDemand(a) {
  const b = a;
  let c = b;
  c += 2;
  return [a, c];
}

function pair(n) {
  return [n + 1, n === 0 ? null : n - 1];
}

function usePair(n) {
  const [up, down] = pair(n);
  if (down !== null) {
    return up + down;
  }
  return up;
}

function drain(start) {
  let cur = start;
  let steps = 0;
  while (cur !== null) {
    steps = steps + 1;
    cur = cur > 0 ? cur - 1 : null;
  }
  return steps;
}

function lenOf(xs) {
  return xs.length + 1;
}

function notNull(x) {
  if (!(x === null)) {
    return x - 1;
  }
  return null;
}

// lhl-case: orZero [null]
// lhl-case: orZero [4]
// lhl-case: defaulted [{"undefined": true}]
// lhl-case: defaulted []
// lhl-case: defaulted [9]
// lhl-case: guardAnd [null]
// lhl-case: guardAnd [2]
// lhl-case: guardAnd [5]
// lhl-case: guardOr [{"undefined": true}]
// lhl-case: guardOr [1]
// lhl-case: copyDemand [3]
// lhl-case: usePair [0]
// lhl-case: usePair [5]
// lhl-case: drain [0]
// lhl-case: drain [4]
// lhl-case: drain [null]
// lhl-case: lenOf [[1, 2, 3]]
// lhl-case: lenOf [null]
// lhl-case: notNull [null]
// lhl-case: notNull [8]
