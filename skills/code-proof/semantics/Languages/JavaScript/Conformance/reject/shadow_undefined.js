// expect-reject: binding undefined shadows a function or reserved name
"use strict";
function f(a) {
  const undefined = 5;
  return a === undefined;
}
