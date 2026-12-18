// expect-reject: operand of + of type arr|bool|null|num|undef, not statically a Number
"use strict";
function f(xs) {
  return xs[0] + 1;
}
