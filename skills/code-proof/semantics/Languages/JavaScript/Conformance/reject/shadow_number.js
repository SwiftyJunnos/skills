// expect-reject: function Number shadows a reserved name
"use strict";
function Number() {
  return 0;
}
function f() {
  return 1 + 1;
}
