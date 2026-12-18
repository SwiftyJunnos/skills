// expect-reject: try (TryStatement)
"use strict";
function f(a) {
  try {
    return a;
  } catch (e) {
    return 0;
  }
}
