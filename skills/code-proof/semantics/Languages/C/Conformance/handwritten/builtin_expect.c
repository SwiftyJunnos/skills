// `__builtin_expect(e, c)`, a branch-prediction hint (clang's
// documentation: `long __builtin_expect(long, long)`): its value is `e`
// converted to `long`, and the integer literal `c` has no effect. The
// usual wrappers are `likely(x)` / `unlikely(x)`, `__builtin_expect((x)
// != 0, 1)` / `0`, written out here (function-like macros are outside the
// slice).
#include <stdint.h>

// A guard that is expected false, and one expected true.
static int32_t clamp_div(int32_t a, int32_t b) {
  if (__builtin_expect((b == 0) != 0, 0)) return -1;
  if (__builtin_expect((a >= 0) != 0, 1)) return a / b;
  return -(a / b);
}

int32_t cdiv(int32_t a, int32_t b) { return clamp_div(a, b); }

// The value itself: `e` converted to long (a negative int keeps its value,
// an unsigned long above LONG_MAX wraps, the pinned conversion), with a
// negative expected value and a long one.
int64_t value(int32_t x, uint64_t u) {
  long a = __builtin_expect(x, -1);
  long b = __builtin_expect(u, 0L);
  return a + (b < 0) * 1000;
}

// `e` evaluated once, overflow in it undefined.
int32_t loop(int32_t n) {
  int32_t s = 0, i = 0;
  while (__builtin_expect(i < n, 1)) { s += i; i++; }
  return (int32_t)__builtin_expect(s + n, 0);
}

// Formerly a rejection program.
int f(long x) {
  return __builtin_expect(x, 0) ? 1 : 2;
}

// lhl-case: f [0]
// lhl-case: f [-9223372036854775808]
// lhl-case: cdiv [7,2]
// lhl-case: cdiv [7,0]
// lhl-case: cdiv [-7,2]
// lhl-case: cdiv [-2147483648,-1]
// lhl-case: value [-5,3]
// lhl-case: value [5,18446744073709551615]
// lhl-case: value [0,9223372036854775808]
// lhl-case: loop [0]
// lhl-case: loop [5]
// lhl-case: loop [-3]
// lhl-case: loop [2147483647]
