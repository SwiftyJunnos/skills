// expect-reject: slice bound of type null, not statically a Number
"use strict";
function f(xs) {
  return xs.slice(null);
}
