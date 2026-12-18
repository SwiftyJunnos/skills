"use strict";
// Arrays: identity, aliasing through push, slice and concat copies, indexing
// out of range (undefined, no bounds error), length, method receivers that are not
// arrays (indexing a non-array is rejected: reject/index_scalar_*).

function alias(xs) {
  const ys = xs;
  ys.push(9);
  return [xs, xs === ys, xs.length];
}

function copies(xs) {
  const a = xs.slice();
  const b = xs.concat();
  a.push(1);
  b.push(2);
  return [xs, a, b, a === xs, b === xs];
}

function nested(xs) {
  const inner = [1];
  const outer = [inner, inner];
  inner.push(2);
  const flat = outer.concat(inner, 3, [[4]]);
  return [outer, flat, outer[0] === outer[1], flat[0] === inner];
}

function sliceArgs(xs, a, b) {
  return xs.slice(a, b);
}

function sliceOne(xs, a) {
  return xs.slice(a);
}

function at(xs, i) {
  return xs[i];
}

function len(v) {
  return v.length;
}

function pushAll(xs, ys) {
  const n = xs.push(...ys, 0, ...ys);
  return [n, xs];
}

function pushNone(xs) {
  return [xs.push(), xs];
}

function pushOnto(v, w) {
  return v.push(w);
}

function sliceOf(v) {
  return v.slice(0, 1);
}

function selfPush(xs) {
  xs.push(...xs);
  return xs;
}

function sameArg(xs) {
  return [xs === xs, [] === [], xs !== xs.slice()];
}

// lhl-case: alias [[1, 2]]
// lhl-case: copies [[5]]
// lhl-case: nested [[]]
// lhl-case: sliceArgs [[0, 1, 2, 3, 4], 1, 3]
// lhl-case: sliceArgs [[0, 1, 2, 3, 4], -2, {"undefined": true}]
// lhl-case: sliceArgs [[0, 1, 2, 3, 4], {"undefined": true}, -1]
// lhl-case: sliceArgs [[0, 1, 2, 3, 4], 3, 1]
// lhl-case: sliceArgs [[0, 1, 2, 3, 4], -99, 99]
// lhl-case: sliceArgs [[0, 1, 2, 3, 4], 9007199254740991, -9007199254740991]
// lhl-case: sliceArgs [[], -1, 1]
// lhl-case: sliceOne [[0, 1, 2], 2]
// lhl-case: sliceOne [[0, 1, 2], -1]
// lhl-case: at [[10, 20, 30], 0]
// lhl-case: at [[10, 20, 30], 2]
// lhl-case: at [[10, 20, 30], 3]
// lhl-case: at [[10, 20, 30], -1]
// lhl-case: at [[10, 20, 30], 9007199254740991]
// lhl-case: at [[[1, 2]], 0]
// lhl-case: len [[1, 2, 3]]
// lhl-case: len [[]]
// lhl-case: len [5]
// lhl-case: len [false]
// lhl-case: len [null]
// lhl-case: len [{"undefined": true}]
// lhl-case: pushAll [[1], [2, 3]]
// lhl-case: pushAll [[], []]
// lhl-case: pushAll [[], 5]
// lhl-case: pushAll [[], null]
// lhl-case: pushNone [[4]]
// lhl-case: pushOnto [[1], 2]
// lhl-case: pushOnto [3, 2]
// lhl-case: pushOnto [null, 2]
// lhl-case: pushOnto [{"undefined": true}, 2]
// lhl-case: sliceOf [[1, 2]]
// lhl-case: sliceOf [true]
// lhl-case: sliceOf [null]
// lhl-case: selfPush [[1, 2]]
// lhl-case: sameArg [[1]]
