// expect-reject: indexed value of type null, not statically an array
"use strict";
function f() {
  const v = null;
  return v[0];
}
