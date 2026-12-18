// expect-reject: numeric literal 9007199254740992 beyond 2^53 - 1 (unsafe integer)
"use strict";
function f() {
  return -9007199254740992;
}
