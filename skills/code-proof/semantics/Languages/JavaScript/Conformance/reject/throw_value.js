// expect-reject: throw of something other than new RangeError/TypeError/Error
"use strict";
function f(a) {
  if (a < 1) {
    throw 1;
  }
  return a;
}
