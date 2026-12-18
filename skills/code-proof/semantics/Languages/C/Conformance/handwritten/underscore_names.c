// C17 7.1.3: an identifier beginning with an underscore and a lowercase
// letter (or a digit) is reserved only at file scope; at block scope, as a
// parameter and as a struct member it is the program's. `__x` and `_X` are
// reserved in every scope (reject/underscore_*.c).
#include <stdint.h>

struct span { int32_t _lo; int32_t _hi; };

int32_t width(struct span s) { return s._hi - s._lo; }

int32_t scale(int32_t _k, int32_t _0) {
  int32_t _a = _k * 2;
  int32_t _ = _a + _0;
  for (int32_t _i = 0; _i < 3; _i++) {
    _ += _i;
  }
  return _;
}

struct span shift(struct span s, int32_t _d) {
  struct span _r = {s._lo + _d, s._hi + _d};
  return _r;
}

// lhl-case: width [[3,10]]
// lhl-case: width [[-2147483648,1]]
// lhl-case: scale [5,1]
// lhl-case: scale [1073741824,0]
// lhl-case: shift [[1,2],7]
// lhl-case: shift [[1,2147483647],1]
