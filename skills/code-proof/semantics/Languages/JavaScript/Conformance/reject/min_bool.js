// expect-reject: Math.min argument of type bool, not statically a Number
"use strict";
function f(a) {
  return Math.min(true, a);
}
