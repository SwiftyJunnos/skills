// A negated constant (`-1`, `-(3)`, `-sizeof x`) beside a call: the
// negation of a constant that fits its type cannot fail, so the call is the
// only operand that may end abruptly and the unspecified order (C17 6.5p3)
// is not observable. Date code computes `-1 - f(x)` for days before an
// epoch.
#include <stdint.h>
#include <stdlib.h>

static int32_t floor_div(int32_t a, int32_t b) {
  int32_t q = a / b;
  return (a % b != 0 && (a < 0) != (b < 0)) ? q - 1 : q;
}

static int32_t must_pos(int32_t x) {
  if (x < 0) abort();
  return x;
}

static int32_t sub(int32_t a, int32_t b) { return a - b; }

int32_t before_epoch(int32_t days) {
  return -1 - floor_div(days, 7);
}

int32_t scaled(int32_t x) {
  return floor_div(x, 3) * -2 + -(4);
}

int32_t args(int32_t x) {
  return sub(-3, must_pos(x));
}

long size_off(int32_t x) {
  int32_t a[3] = { 0, 0, 0 };
  return -sizeof a + must_pos(x);
}

uint32_t unsigned_neg(uint32_t x) {
  return -1u - (uint32_t)must_pos((int32_t)x);
}

// The subtraction overflows after the call: ub.
int32_t edge(int32_t x) {
  return -2 - must_pos(x);
}

// lhl-case: before_epoch [0]
// lhl-case: before_epoch [-1]
// lhl-case: before_epoch [15]
// lhl-case: before_epoch [-2147483648]
// lhl-case: scaled [9]
// lhl-case: scaled [-7]
// lhl-case: scaled [2147483647]
// lhl-case: args [4]
// lhl-case: args [-4]
// lhl-case: args [2147483647]
// lhl-case: size_off [5]
// lhl-case: size_off [-1]
// lhl-case: unsigned_neg [5]
// lhl-case: unsigned_neg [4294967295]
// lhl-case: edge [3]
// lhl-case: edge [2147483647]
// lhl-case: edge [-3]
