// expect-reject: call of inc without argument 1
"use strict";
function inc(n) {
  return n + 1;
}
function f() {
  return inc();
}
