// expect-reject: indexed value of type bool, not statically an array
"use strict";
function f(i) {
  return true[i + 0];
}
