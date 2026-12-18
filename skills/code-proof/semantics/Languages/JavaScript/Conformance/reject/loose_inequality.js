// expect-reject: != (loose inequality; use !==)
"use strict";
function f(a) {
  return a != null;
}
