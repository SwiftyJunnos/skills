// A local declared without an initializer whose first write is passing &x
// to an out-parameter (`int leap; ... f(year, &leap);`). The copy-in reads x,
// so this is admitted only if the callee writes *p before reading it on
// every path to a return (then the indeterminate value is never observed;
// the translation copies in a zero). Otherwise rejected, naming the call
// (reject/uninit_out_*.c).
#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>

static int32_t years_to_days(int32_t year, bool *is_leap) {
  bool leap = (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
  *is_leap = leap;
  return (year - 1970) * 365;
}

static void split(int32_t v, int32_t *hi, int32_t *lo) {
  if (v < 0) abort();
  *hi = v / 100;
  *lo = v % 100;
}

static int32_t clamp(int32_t v, int32_t *out) {
  if (v > 1000) {
    *out = 1000;
    return 1;
  }
  *out = v;
  return 0;
}

static int32_t clamp_twice(int32_t v, int32_t *out) {
  int32_t r = clamp(v, out);
  *out += 1;
  return r;
}

struct span { int32_t lo; int32_t hi; };

static void mk_span(int32_t a, struct span *s) {
  struct span t = {a, a + 1};
  *s = t;
}

int32_t days(int32_t year) {
  bool leap;
  int32_t d = years_to_days(year, &leap);
  return d + leap;
}

int32_t digits(int32_t v) {
  int32_t hi, lo;
  split(v, &hi, &lo);
  return hi * 1000 + lo;
}

int32_t clamped(int32_t v) {
  int32_t c;
  int32_t was = clamp_twice(v, &c);
  return was * 10000 + c;
}

int32_t in_loop(int32_t n) {
  int32_t s = 0;
  for (int32_t i = 0; i < n; i++) {
    int32_t c;
    clamp(i * 400, &c);
    s += c;
  }
  return s;
}

int32_t one_branch(int32_t v) {
  int32_t c;
  if (v > 0) {
    clamp(v, &c);
  } else {
    c = -1;
  }
  return c;
}

int32_t span_width(int32_t a) {
  int32_t x;
  struct span s = {0, 0};
  mk_span(a, &s);
  clamp(s.hi - s.lo, &x);
  return x;
}

// lhl-case: days [2000]
// lhl-case: days [1900]
// lhl-case: days [2024]
// lhl-case: days [-2147483648]
// lhl-case: digits [12345]
// lhl-case: digits [-1]
// lhl-case: clamped [5]
// lhl-case: clamped [5000]
// lhl-case: clamped [2147483647]
// lhl-case: in_loop [4]
// lhl-case: one_branch [7]
// lhl-case: one_branch [0]
// lhl-case: span_width [3]
// lhl-case: span_width [2147483647]

// Formerly a rejection program (`int x; set(&x); return x;`, rejected as
// a read of x before callees that write first were recognised), now
// translated: set writes *p before any read.
void set(int *p) { *p = 1; }
int f(void) {
  int x;
  set(&x);
  return x;
}

// lhl-case: f []

// A struct local without an initializer whose first write is passing &s to
// an out-parameter written whole first: every member is assigned by the call.
static void mk_pair(int32_t a, struct span *s) {
  struct span t = {a * 2, a * 3};
  *s = t;
}

int32_t pair_sum(int32_t a) {
  struct span s;
  mk_pair(a, &s);
  return s.lo + s.hi;
}

// lhl-case: pair_sum [4]
// lhl-case: pair_sum [1000000000]
