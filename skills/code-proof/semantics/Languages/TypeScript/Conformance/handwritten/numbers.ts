// Numbers: safe integers, + and - exact up to 2^53 - 1, negation, Math.min, and
// results leaving the safe range (RANGE on both sides: the oracle's instrumented
// emitted JavaScript stops there too); compound assignment and ++/--.

function add(a: number, b: number): number {
  return a + b;
}

function sub(a: number, b: number): number {
  return a - b;
}

function neg(a: number): number {
  return -a;
}

function negZero(a: number): [number, boolean, boolean, number, number[]] {
  const z = -a;
  return [z, z === 0, z < 0, Math.min(z, 0), [z].slice(z)];
}

function min3(a: number, b: number, c: number): number {
  return Math.min(a, b, c);
}

function nearMax(): number[] {
  const m = 9007199254740991;
  return [m, m - 1, -m, m - m, m + -m];
}

function climb(start: number, steps: number): number {
  let x = start;
  for (let i = 0; i < steps; i++) {
    x += 1;
  }
  return x;
}

function decr(a: number): number {
  let x = a;
  x--;
  x -= 2;
  --x;
  return x;
}

function compare(a: number, b: number): boolean[] {
  return [a < b, a <= b, a > b, a >= b, a === b, a !== b];
}

// lhl-case: add [2, 3]
// lhl-case: add [-7, 3]
// lhl-case: add [9007199254740990, 1]
// lhl-case: add [9007199254740991, 1]
// lhl-case: add [9007199254740991, 9007199254740991]
// lhl-case: add [-9007199254740991, -1]
// lhl-case: add [4503599627370496, 4503599627370495]
// lhl-case: sub [-9007199254740990, 1]
// lhl-case: sub [-9007199254740991, 1]
// lhl-case: sub [0, 9007199254740991]
// lhl-case: neg [9007199254740991]
// lhl-case: neg [-4]
// lhl-case: negZero [0]
// lhl-case: min3 [3, -1, 2]
// lhl-case: min3 [-9007199254740991, 9007199254740991, 0]
// lhl-case: nearMax []
// lhl-case: climb [9007199254740989, 2]
// lhl-case: climb [9007199254740989, 3]
// lhl-case: climb [0, 500]
// lhl-case: decr [0]
// lhl-case: decr [-9007199254740987]
// lhl-case: decr [-9007199254740988]
// lhl-case: compare [1, 2]
// lhl-case: compare [2, 2]
// lhl-case: compare [-9007199254740991, 9007199254740991]
