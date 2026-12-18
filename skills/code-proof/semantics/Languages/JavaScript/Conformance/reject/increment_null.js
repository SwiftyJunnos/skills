// expect-reject: operand of + of type null, not statically a Number
"use strict";
function f() {
  let x = null;
  x++;
  return x;
}
