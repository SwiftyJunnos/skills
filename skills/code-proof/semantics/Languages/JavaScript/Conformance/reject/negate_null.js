// expect-reject: operand of unary - of type null, not statically a Number
"use strict";
function f() {
  return -null;
}
