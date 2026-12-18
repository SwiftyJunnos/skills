// expect-reject: nested function declarations
"use strict";
function f(a) {
  function g() {
    return 1;
  }
  return a + g();
}
