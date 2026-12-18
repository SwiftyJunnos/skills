// expect-reject: spread arguments (only in push)
"use strict";
function f(a) {
  return Math.min(...a);
}
