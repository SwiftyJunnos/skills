// expect-reject: binding Math shadows a function or reserved name
"use strict";
function f(a) {
  const Math = [];
  return a;
}
