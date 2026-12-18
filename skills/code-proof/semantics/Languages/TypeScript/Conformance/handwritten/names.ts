// Names: functions named like Object.prototype members (the frontend's tables
// are Maps, never objects keyed by program names), a parameter named like a type,
// block-scoped shadowing of a parameter.
type n = number;

function __proto__(x: number): number {
  return x + 1;
}

function constructor(n: n): number {
  return __proto__(n);
}

function hasOwnProperty(toString: number): number[] {
  const out: number[] = [];
  {
    const toString = 5;
    out.push(toString);
  }
  out.push(toString);
  return out;
}

// lhl-case: constructor [1]
// lhl-case: __proto__ [2]
// lhl-case: hasOwnProperty [7]
