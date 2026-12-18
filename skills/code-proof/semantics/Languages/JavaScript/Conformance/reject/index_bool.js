// expect-reject: array index of type bool, not statically a Number
"use strict";
function f() {
  const xs = [1, 2];
  return xs[true];
}
