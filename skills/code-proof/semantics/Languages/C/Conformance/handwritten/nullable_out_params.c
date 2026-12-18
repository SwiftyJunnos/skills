// A nullable out-parameter guarded by the callee: `if (!p) p = &d;` with `d`
// a local of the pointee's type. Called with NULL (or 0) the callee works on
// its own `d`; called with &x, on x. Modelled by copy-in/copy-out: a null
// argument copies in d's initial value and drops the copy-out. Without an
// initializer, d is indeterminate: a null argument is then admitted only if
// the callee writes *p before reading it on every path (reject/nullable_*.c).
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

// The shape of a division helper with an optional remainder.
static int32_t divmod(int32_t a, int32_t b, int32_t *rem) {
  int32_t d;
  if (!rem) rem = &d;
  *rem = a % b;
  return a / b;
}

// A fallback with an initializer: the callee reads it.
static int32_t counter(int32_t step, int32_t *acc) {
  int32_t local = 100;
  if (acc == NULL) acc = &local;
  *acc += step;
  return *acc;
}

struct pos { int32_t line; int32_t col; };

// A struct pointee, written whole before any read.
static int32_t locate(int32_t off, struct pos *out) {
  struct pos tmp;
  if (out == 0) {
    out = &tmp;
  }
  struct pos p = {off / 80, off % 80};
  *out = p;
  return out->line + out->col;
}

// Written on every path, one of which aborts.
static int32_t checked(int32_t a, int32_t *res) {
  int32_t d;
  if (!res) res = &d;
  if (a < 0) abort();
  if (a > 10) {
    *res = 10;
    return 1;
  }
  *res = a;
  return 0;
}

// Passed on to another guarded function that writes it first.
static int32_t divmod2(int32_t a, int32_t *rem) {
  int32_t d;
  if (!rem) rem = &d;
  int32_t q = divmod(a, 7, rem);
  return q + *rem;
}

int32_t quotient(int32_t a, int32_t b) {
  return divmod(a, b, NULL);
}

int32_t remainder_of(int32_t a, int32_t b) {
  int32_t r = 0;
  int32_t q = divmod(a, b, &r);
  return q * 1000 + r;
}

int32_t zero_arg(int32_t a) {
  return divmod(a, 3, 0);
}

int32_t count(int32_t step) {
  int32_t mine = 1;
  int32_t a = counter(step, NULL);
  int32_t b = counter(step, &mine);
  int32_t c = counter(step, NULL);
  return a * 10000 + b * 100 + c + mine;
}

int32_t where(int32_t off) {
  struct pos p = {0, 0};
  int32_t s = locate(off, &p);
  int32_t t = locate(off, NULL);
  return t * 10000 + s * 100 + p.col;
}

int32_t check_both(int32_t a) {
  int32_t r = -1;
  int32_t x = checked(a, NULL);
  int32_t y = checked(a, &r);
  return x * 100 + y * 10 + r;
}

int32_t passed_on(int32_t a) {
  int32_t r = 0;
  int32_t x = divmod2(a, NULL);
  int32_t y = divmod2(a, &r);
  return x * 1000 + y * 10 + r;
}

// lhl-case: quotient [7,2]
// lhl-case: quotient [7,0]
// lhl-case: quotient [-2147483648,-1]
// lhl-case: remainder_of [-7,2]
// lhl-case: remainder_of [7,0]
// lhl-case: zero_arg [10]
// lhl-case: count [5]
// lhl-case: count [2147483647]
// lhl-case: where [170]
// lhl-case: where [79]
// lhl-case: check_both [3]
// lhl-case: check_both [11]
// lhl-case: check_both [-1]
// lhl-case: passed_on [20]
// lhl-case: passed_on [-2147483648]
