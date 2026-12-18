// expect-reject: operand of - of type undef, not statically a Number
"use strict";
function f() {
  return 1 - undefined;
}
