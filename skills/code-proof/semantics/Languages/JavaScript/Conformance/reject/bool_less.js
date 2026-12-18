// expect-reject: operand of < of type bool, not statically a Number
"use strict";
function f() {
  return true < 2;
}
