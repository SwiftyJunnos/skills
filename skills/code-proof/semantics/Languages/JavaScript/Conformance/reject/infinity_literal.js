// expect-reject: numeric literal 1e999 (only decimal integers)
"use strict";
function f() {
  return 1e999 === null;
}
