// expect-reject: not a local binding (implicit global)
"use strict";
function f(a) {
  total = a;
  return a;
}
