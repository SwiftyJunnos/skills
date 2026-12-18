// expect-reject: binding Array shadows a function or reserved name
"use strict";
function f(a) {
  const Array = a;
  return a + 1;
}
