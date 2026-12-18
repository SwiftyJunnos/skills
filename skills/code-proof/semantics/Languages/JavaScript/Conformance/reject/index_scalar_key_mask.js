// expect-reject: indexed value of type num, not statically an array
"use strict";
// Found by review: on a Number receiver V8 converts the key (ToPropertyKey); a
// 5000-deep nested array key overflows the stack there, which the slice does not
// model (it gave undefined, masked by the later throw: a wrong agree).
function f() {
  let x = [0];
  for (let i = 0; i < 5000; i++) {
    x = [x];
  }
  (1)[x];
  throw new RangeError("later");
}
