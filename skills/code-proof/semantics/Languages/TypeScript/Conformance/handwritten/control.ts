// Control flow: for loops with break/continue (the update runs after continue),
// while, nested loops, early return, block scoping and the temporal dead zone.

function sumTo(n: number): number {
  let s = 0;
  for (let i = 1; i <= n; i++) {
    s += i;
  }
  return s;
}

function skipOdd(n: number): number[] {
  const out: number[] = [];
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

function grid(n: number): number[][] {
  const out: number[][] = [];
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

function fromIndex(xs: number[], k: number): number | null | undefined {
  for (let i = 0; i < xs.length; i++) {
    if (i >= k) {
      return xs[i];
    }
  }
  return null;
}

function shadow(n: number): number[] {
  const out: number[] = [];
  const x = n;
  {
    const x = n + 1;
    out.push(x);
  }
  out.push(x);
  return out;
}

function sign(n: number): number {
  if (n < 0) {
    return -1;
  } else if (n === 0) {
    return 0;
  } else {
    return 1;
  }
}

// lhl-case: sumTo [0]
// lhl-case: sumTo [10]
// lhl-case: sumTo [300]
// lhl-case: skipOdd [10]
// lhl-case: skipOdd [3]
// lhl-case: grid [3]
// lhl-case: grid [0]
// lhl-case: fromIndex [[1, 5, 9], 1]
// lhl-case: fromIndex [[1, 5, 9], 10]
// lhl-case: fromIndex [[], 0]
// lhl-case: shadow [1]
// lhl-case: sign [-9007199254740991]
// lhl-case: sign [0]
// lhl-case: sign [3]
