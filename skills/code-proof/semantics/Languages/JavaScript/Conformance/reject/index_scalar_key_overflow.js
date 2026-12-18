// expect-reject: indexed value of type num, not statically an array
"use strict";
function f() {
  let x = [0];
  for (let i = 0; i < 5000; i++) {
    x = [x];
  }
  return (1)[x];
}
