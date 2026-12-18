// expect-reject: operand of + of type null|num, not statically a Number
"use strict";
function f(a) {
  let x = a;
  if (x !== null) {
    x = a < 0 ? null : 1;
  }
  return x + 1;
}
