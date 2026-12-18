// Casts to void as statements (C17 6.3.2.2): the operand is evaluated and its
// value discarded. `(void)0` is what an empty assertion macro expands to, `(void)x` marks an
// unused parameter, `(void)f(x)` discards a result. A discarded operation
// that is undefined is still undefined (the operand is evaluated).
#include <stdint.h>
#include <stdlib.h>

#define CHECKED ((void)0)

static int32_t calls(int32_t a) {
  if (a < 0) abort();
  return a * 2;
}

int32_t unused_param(int32_t a, int32_t b) {
  (void)b;
  CHECKED;
  (void)0;
  return a + 1;
}

int32_t discard_result(int32_t a) {
  (void)calls(a);
  (void)(calls(a) + 1);
  return a;
}

int32_t discard_ub(int32_t a) {
  (void)(a + 1);
  return 0;
}

int32_t discard_div(int32_t a, int32_t b) {
  (void)(a / b);
  return 7;
}

int32_t discard_index(int32_t i) {
  int32_t t[3] = {1, 2, 3};
  (void)t[i];
  return i;
}

void nothing(int32_t a) {
  (void)a;
}

static int32_t take(int32_t *p) {
  int32_t old = *p;
  *p = old + 1;
  return old;
}

int32_t discard_out(int32_t a) {
  (void)take(&a);
  return a;
}

// Formerly a rejection program (rejected as a cast to void before this
// slice), now translated.
int f(int a) {
  (void)a;
  return 1;
}

// lhl-case: unused_param [1,2]
// lhl-case: unused_param [2147483647,0]
// lhl-case: discard_result [5]
// lhl-case: discard_result [-1]
// lhl-case: discard_result [1073741824]
// lhl-case: discard_ub [1]
// lhl-case: discard_ub [2147483647]
// lhl-case: discard_div [1,0]
// lhl-case: discard_div [-2147483648,-1]
// lhl-case: discard_div [6,3]
// lhl-case: discard_index [2]
// lhl-case: discard_index [3]
// lhl-case: discard_index [-1]
// lhl-case: nothing [4]
// lhl-case: discard_out [4]
// lhl-case: discard_out [2147483647]
// lhl-case: f [9]
