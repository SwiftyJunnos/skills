// expect-reject: method indexOf (only slice, concat, push, Math.min)
"use strict";
function f(a) {
  return a.indexOf(1);
}
