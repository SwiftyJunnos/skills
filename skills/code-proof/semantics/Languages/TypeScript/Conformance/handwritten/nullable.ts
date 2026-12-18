// The nullable cursor: number | null and optional parameters (number | undefined),
// narrowed by === / !== in if, while, ?:, && and ||; pair returns destructured.

function orZero(x: number | null): number {
  if (x === null) {
    return 0;
  }
  return x + 1;
}

function defaulted(x?: number): number {
  const y = x === undefined ? 5 : x;
  return y - 1;
}

function guardAnd(x: number | null): boolean {
  return x !== null && x < 3;
}

function guardOr(x: number | undefined): boolean {
  return x === undefined || x > 3;
}

function pair(n: number): [number, number | null] {
  return [n + 1, n === 0 ? null : n - 1];
}

function usePair(n: number): number {
  const [up, down] = pair(n);
  if (down !== null) {
    return up + down;
  }
  return up;
}

function drain(start: number | null): [number, number | null] {
  let cur: number | null = start;
  let steps = 0;
  while (cur !== null) {
    steps = steps + 1;
    cur = cur > 0 ? cur - 1 : null;
  }
  return [steps, cur];
}

function both(a: number | null, b: number | null): number | null {
  if (a === null || b === null) {
    return null;
  }
  return Math.min(a, b);
}

function kinds(v: number | boolean | null | undefined | number[]): [boolean, boolean, number] {
  return [!v, !!v, v ? 1 : 0];
}

// lhl-case: orZero [null]
// lhl-case: orZero [4]
// lhl-case: orZero [9007199254740991]
// lhl-case: defaulted []
// lhl-case: defaulted [{"undefined": true}]
// lhl-case: defaulted [10]
// lhl-case: guardAnd [null]
// lhl-case: guardAnd [2]
// lhl-case: guardAnd [3]
// lhl-case: guardOr [{"undefined": true}]
// lhl-case: guardOr [3]
// lhl-case: guardOr [4]
// lhl-case: usePair [0]
// lhl-case: usePair [5]
// lhl-case: drain [3]
// lhl-case: drain [null]
// lhl-case: drain [-2]
// lhl-case: both [1, null]
// lhl-case: both [null, null]
// lhl-case: both [4, -9007199254740991]
// lhl-case: kinds [0]
// lhl-case: kinds [7]
// lhl-case: kinds [null]
// lhl-case: kinds [{"undefined": true}]
// lhl-case: kinds [true]
// lhl-case: kinds [false]
// lhl-case: kinds [[]]
