// expect-reject: function g used as a value
"use strict";
function g() {
  return 1;
}
function f() {
  return [g];
}
