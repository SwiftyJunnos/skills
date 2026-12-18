// Errors: throw new RangeError / TypeError / Error, their order against earlier
// effects (a mutation before the throw stays visible to the caller's argument),
// and the error ending a loop.

function check(n: number): number {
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

function after(xs: number[], n: number): number[] {
  xs.push(1);
  check(n);
  xs.push(2);
  return xs;
}

function firstBad(ns: number[]): number {
  let total = 0;
  for (let i = 0; i < ns.length; i++) {
    total += check(i + ns.length);
  }
  return total;
}

function pageSize(size: number): number {
  if (size < 1) {
    throw new RangeError("pageSize must be >= 1");
  }
  return size;
}

// lhl-case: check [0]
// lhl-case: check [101]
// lhl-case: check [50]
// lhl-case: check [7]
// lhl-case: after [[], 3]
// lhl-case: after [[], 0]
// lhl-case: firstBad [[1, 2, 3]]
// lhl-case: firstBad [[1, 0, 3]]
// lhl-case: firstBad [[1, 200]]
// lhl-case: firstBad [[]]
// lhl-case: pageSize [0]
// lhl-case: pageSize [-1]
// lhl-case: pageSize [-9007199254740991]
// lhl-case: pageSize [1]
