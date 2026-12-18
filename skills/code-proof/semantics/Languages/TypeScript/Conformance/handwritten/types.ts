// Type erasure: aliases, named tuple members, Array<T> and ReadonlyArray<T>,
// literal types, boolean, optional parameters, void results, unions with arrays.
// None has a run-time effect; parameter kinds bound each signature (element
// types are not trusted: `items` of a Chunk parameter is any value of the slice).
type Cursor = number | null;
type Chunk = [items: number[], next: Cursor];
type Small = 1 | 2 | 3;

function chunk(xs: Array<number>, at: number): Chunk {
  return [xs.slice(0, at), at < xs.length ? at : null];
}

function firstOf(c: Chunk): number | null {
  const [items, next] = c;
  const ys = chunk([5, 6], 1);
  return next === null ? ys[0].length : null;
}

function view(xs: ReadonlyArray<number>): number[] {
  return xs.slice(1);
}

function bump(s: Small, flag: boolean, yes: true): [number, boolean] {
  return [s + 1, flag && yes];
}

function nothing(xs: number[]): void {
  xs.push(xs.length);
}

function callNothing(xs: number[]): [void, number[]] {
  const r = nothing(xs);
  return [r, xs];
}

function pick(v: number[] | number | null): number | null {
  if (v === null) {
    return null;
  }
  return 0;
}

function opt(a: number, b?: number, c?: boolean): (number | boolean | undefined)[] {
  return [a, b, c];
}

// lhl-case: chunk [[1, 2, 3], 2]
// lhl-case: chunk [[1, 2, 3], 3]
// lhl-case: firstOf [[[4, 5], 1]]
// lhl-case: firstOf [[[4, 5], null]]
// lhl-case: firstOf [[[], 0]]
// lhl-case: view [[1, 2, 3]]
// lhl-case: bump [3, true, true]
// lhl-case: bump [1, false, true]
// lhl-case: callNothing [[7]]
// lhl-case: pick [null]
// lhl-case: pick [[1]]
// lhl-case: pick [4]
// lhl-case: opt [1]
// lhl-case: opt [1, 2]
// lhl-case: opt [1, {"undefined": true}, false]
