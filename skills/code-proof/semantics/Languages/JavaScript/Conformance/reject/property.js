// expect-reject: property size (only .length, and method calls)
"use strict";
function f(a) {
  return a.size;
}
