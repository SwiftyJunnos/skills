// expect-reject: indexed value of type arr|num, not statically an array
"use strict";
function f(n) {
  const v = n < 0 ? 5 : [n];
  return v[0];
}
