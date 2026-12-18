// expect-reject: argument 1 of inc of type null, not statically a Number
"use strict";
function inc(n) {
  return n + 1;
}
function f() {
  return inc(null);
}
