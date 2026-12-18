// expect-reject: node --check: SyntaxError: Duplicate parameter name not allowed in this context
"use strict";
function f(a, a) {
  return a;
}
