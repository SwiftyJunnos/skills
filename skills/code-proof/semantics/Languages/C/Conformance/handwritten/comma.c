// The comma operator (C17 6.5.17): the left operand is evaluated and
// discarded, then the right, whose value is the result; a sequence point lies
// between. As a statement, in `for` headers, and inside expressions.
#include <stdint.h>
#include <stdlib.h>

static int32_t twice(int32_t a) {
  if (a < 0) abort();
  return 2 * a;
}

static void check(int32_t a) {
  if (a == 13) abort();
}

int32_t stmt(int32_t a, int32_t b) {
  int32_t x, y;
  x = a, y = b;
  x += 1, y -= 1, x ^= y;
  return x;
}

int32_t for_header(int32_t n) {
  int32_t s = 0;
  int32_t i, j;
  for (i = 0, j = n; i < j; i++, j--) {
    s += j - i;
  }
  return s;
}

int32_t value(int32_t a) {
  int32_t r = (a + 1, a * 3);
  return r;
}

int32_t left_ub(int32_t a) {
  return (a + 1, 5);
}

int32_t calls(int32_t a) {
  int32_t r = (twice(a), twice(a + 1));
  return r;
}

int32_t void_left(int32_t a) {
  return (check(a), a + 1);
}

int32_t cast_left(int32_t a) {
  int32_t r = ((void)twice(a), 9);
  return r;
}

int32_t in_cond(int32_t a) {
  int32_t n = 0;
  while ((twice(n), n < a)) {
    n++;
  }
  return n;
}

int32_t nested(int32_t a) {
  return ((a, a + 1), (a + 2, a * a));
}

int64_t widen(int32_t a) {
  int64_t r = (a, (int64_t)a * 4);
  return r;
}

int32_t step_calls(int32_t n) {
  int32_t s = 0;
  for (int32_t i = 0; i < n; s += twice(i), i++) {
  }
  return s;
}

int32_t discard_stmt(int32_t a) {
  a + 1, a = 2;
  return a;
}

// lhl-case: stmt [1,2]
// lhl-case: stmt [2147483647,0]
// lhl-case: stmt [5,-2147483648]
// lhl-case: for_header [10]
// lhl-case: for_header [0]
// lhl-case: value [4]
// lhl-case: value [2147483647]
// lhl-case: value [715827883]
// lhl-case: left_ub [1]
// lhl-case: left_ub [2147483647]
// lhl-case: calls [3]
// lhl-case: calls [-1]
// lhl-case: calls [1073741823]
// lhl-case: void_left [12]
// lhl-case: void_left [13]
// lhl-case: cast_left [-5]
// lhl-case: cast_left [5]
// lhl-case: in_cond [5]
// lhl-case: in_cond [0]
// lhl-case: in_cond [-3]
// lhl-case: nested [3]
// lhl-case: nested [46341]
// lhl-case: widen [-2147483648]
// lhl-case: step_calls [4]
// lhl-case: step_calls [1073741825]
// lhl-case: discard_stmt [7]
// lhl-case: discard_stmt [2147483647]

// Formerly a rejection program (rejected as the comma operator before this
// slice), now translated.
int f(int a) {
  int b = (a, 2);
  return b;
}

// lhl-case: f [4]

// A local assigned by the left operand of a comma statement is assigned
// before the right operand reads it (check_assigned).
int32_t assigned_left(int32_t a) {
  int32_t x, y;
  y = a, x = y + 1;
  return x;
}

// lhl-case: assigned_left [1]
// lhl-case: assigned_left [2147483647]
