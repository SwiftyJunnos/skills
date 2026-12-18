// expect-reject: assignment to a const binding
"use strict";
function f(a) {
  const b = a;
  b = 2;
  return b;
}
