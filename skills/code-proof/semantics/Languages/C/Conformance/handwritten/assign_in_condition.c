// An assignment inside the controlling expression of an `if`, `switch`,
// `while` or `for`: `if ((x = f(y)) != 0)`, `while ((c = next(s)) > 0)`.
// The assignment is sequenced before the comparison that uses its value
// (C17 6.5.16p3); a loop's runs before every test. Time-conversion code
// reads a field and tests it in one condition.
#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>

struct cur { int32_t pos; int32_t end; };

static int32_t digit(int32_t v, int32_t k) {
  for (int32_t i = 0; i < k; i++) v /= 10;
  return v % 10;
}

static int32_t must_pos(int32_t x) {
  if (x < 0) abort();
  return x;
}

static int32_t half(int32_t x) { return x / 2; }

// Formerly a rejection program.
int assign_in_expr(int a) {
  int b = 0;
  if ((b = a)) return 1;
  return b;
}

int32_t first_nonzero_digit(int32_t v) {
  int32_t d;
  int32_t k = 0;
  while ((d = digit(v, k)) == 0 && k < 9) k++;
  return d * 100 + k;
}

int32_t halvings(int32_t x) {
  int32_t n = 0;
  int32_t h;
  for (h = x; (h = half(h)) > 0; n++) {
    if (n > 40) break;
  }
  return n * 1000 + h;
}

// The value of the assignment is the converted, stored value.
int32_t narrow(int32_t x) {
  uint8_t c;
  int32_t loops = 0;
  while ((c = x) != 0) {
    x -= 64;
    loops++;
  }
  return loops;
}

int32_t classify(int32_t x) {
  int32_t q;
  switch ((q = must_pos(x) % 4)) {
    case 0: return 10;
    case 1: return q + 20;
    default: return q;
  }
}

bool flag(int32_t x) {
  bool b;
  if ((b = x > 3)) return !b;
  return b;
}

// A field assigned from its own old value; the struct read only elsewhere.
int32_t step(int32_t pos, int32_t end) {
  struct cur c = { pos, end };
  int32_t n = 0;
  while ((c.pos = c.pos + 3) < end) n++;
  return n * 100 + c.pos;
}

// A continue runs the step and then the assignment again.
int32_t odd_sum(int32_t n) {
  int32_t s = 0, i = 0, v;
  for (; (v = i * 2 + 1) < n; i++) {
    if (v % 3 == 0) continue;
    s += v;
  }
  return s;
}

// The assigned value overflows: ub; an abort in the assigned call.
int32_t over(int32_t x) {
  int32_t y;
  if ((y = x * 2) > 0) return y;
  return -y;
}

int32_t aborts(int32_t x) {
  int32_t y = 0;
  if ((y = must_pos(x)) > 5) return y;
  return y + 1;
}

// lhl-case: assign_in_expr [0]
// lhl-case: assign_in_expr [3]
// lhl-case: first_nonzero_digit [1200]
// lhl-case: first_nonzero_digit [7]
// lhl-case: first_nonzero_digit [0]
// lhl-case: halvings [100]
// lhl-case: halvings [1]
// lhl-case: halvings [-5]
// lhl-case: narrow [256]
// lhl-case: narrow [320]
// lhl-case: narrow [0]
// lhl-case: classify [8]
// lhl-case: classify [9]
// lhl-case: classify [11]
// lhl-case: classify [-1]
// lhl-case: flag [5]
// lhl-case: flag [1]
// lhl-case: step [0,10]
// lhl-case: step [5,4]
// lhl-case: odd_sum [20]
// lhl-case: odd_sum [0]
// lhl-case: over [5]
// lhl-case: over [-5]
// lhl-case: over [1073741824]
// lhl-case: aborts [9]
// lhl-case: aborts [2]
// lhl-case: aborts [-2]
