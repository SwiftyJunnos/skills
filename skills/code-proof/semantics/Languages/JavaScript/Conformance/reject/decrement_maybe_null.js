// expect-reject: operand of - of type null|num, not statically a Number
"use strict";
function f(a) {
  let x = a < 0 ? null : a;
  x--;
  return x;
}
