// expect-reject: arrow functions (closures)
"use strict";
function f(a) {
  const g = (x) => x + a;
  return g(1);
}
