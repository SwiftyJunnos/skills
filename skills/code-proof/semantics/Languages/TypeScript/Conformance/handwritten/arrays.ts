// Arrays: identity, aliasing through push, slice and concat copies, indexing out
// of range (undefined: no bounds error, noUncheckedIndexedAccess types it
// number | undefined; element types are never trusted: an element is any
// value of the slice, so arithmetic on one is rejected), negative and clamped slice bounds, length, spread push.
// Array covariance (number[] assigned to (number | null)[]) is unsound in
// TypeScript's types but modelled: element types are never trusted.

function alias(xs: number[]): [number[], boolean, number] {
  const ys = xs;
  ys.push(9);
  return [xs, xs === ys, xs.length];
}

function copies(xs: number[]): [number[], number[], number[], boolean, boolean] {
  const a = xs.slice();
  const b = xs.concat();
  a.push(1);
  b.push(2);
  return [xs, a, b, a === xs, b === xs];
}

function nested(xs: number[]): [number[][], (number | number[])[], boolean, boolean] {
  const inner = [1];
  const outer = [inner, inner];
  inner.push(xs.length);
  const flat: (number | number[])[] = outer.concat(inner, [[4]]);
  return [outer, flat, outer[0] === outer[1], flat[0] === inner];
}

function sliceArgs(xs: number[], a: number, b?: number): number[] {
  return xs.slice(a, b);
}

function at(xs: number[], i: number): number | undefined {
  return xs[i];
}

function atOr(xs: number[], i: number, dflt: number): number | null | boolean | number[] {
  const v = xs[i];
  return v === undefined ? dflt : v;
}

function pushAll(xs: number[], ys: number[]): [number, number[]] {
  const n = xs.push(...ys, 0, ...ys);
  return [n, xs];
}

function covariant(xs: number[]): [(number | null)[], number[], boolean] {
  const ys: (number | null)[] = xs;
  ys.push(null);
  return [ys, xs, ys === xs];
}

function pairs(n: number): [number, number][] {
  const out: [number, number][] = [];
  for (let i = 0; i < n; i++) {
    out.push([i, n - i]);
  }
  return out;
}

// lhl-case: alias [[1, 2]]
// lhl-case: copies [[3]]
// lhl-case: nested [[5, 6, 7]]
// lhl-case: sliceArgs [[0, 1, 2, 3, 4], 1, 3]
// lhl-case: sliceArgs [[0, 1, 2, 3, 4], -2]
// lhl-case: sliceArgs [[0, 1, 2, 3, 4], 3, 1]
// lhl-case: sliceArgs [[0, 1, 2, 3, 4], -99, 99]
// lhl-case: sliceArgs [[0, 1, 2], 1, -1]
// lhl-case: sliceArgs [[0, 1, 2], 9007199254740991, -9007199254740991]
// lhl-case: at [[10, 20], 1]
// lhl-case: at [[10, 20], 2]
// lhl-case: at [[10, 20], -1]
// lhl-case: at [[], 0]
// lhl-case: atOr [[10, 20], 0, 7]
// lhl-case: atOr [[10, 20], 5, 7]
// lhl-case: atOr [[9007199254740991], 0, 7]
// lhl-case: atOr [[null, true, [1]], 2, 7]
// lhl-case: pushAll [[1], [2, 3]]
// lhl-case: pushAll [[], []]
// lhl-case: covariant [[1, 2]]
// lhl-case: pairs [3]
// lhl-case: pairs [0]
