// expect-reject: array index of type [num], not statically a Number
"use strict";
function f() {
  return [1, 2][[0]];
}
