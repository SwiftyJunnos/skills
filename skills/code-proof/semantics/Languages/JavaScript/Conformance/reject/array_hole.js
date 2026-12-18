// expect-reject: array holes
"use strict";
function f() {
  return [1, , 3];
}
