// expect-reject: node --check: SyntaxError: Lexical declaration cannot appear in a single-statement context
"use strict";
function f(a) {
  if (a) let b = 1;
  return a;
}
