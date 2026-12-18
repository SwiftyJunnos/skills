// expect-reject: AssignmentExpression used as a value
"use strict";
function f(a) {
  let b = 0;
  return (b = a);
}
