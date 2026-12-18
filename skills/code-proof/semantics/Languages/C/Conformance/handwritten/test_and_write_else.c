// A nullable out-parameter written under a null test with an else branch:
// `if (p) *p = x; else ...` and `if (!p) ... else *p = x;`, the else (or
// the null branch) not using p. The present flag picks the branch: with
// NULL the other branch runs and nothing is written, with &x the write
// runs and the value is copied out.
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

// The remainder written when wanted; otherwise the quotient rounded.
static int32_t divr(int32_t a, int32_t b, int32_t *rem) {
  int32_t q = a / b;
  if (rem) *rem = a - q * b; else if (a % b * 2 >= b) q++;
  return q;
}

int32_t divr_both(int32_t a, int32_t b) {
  int32_t r = -1;
  int32_t q1 = divr(a, b, &r);
  int32_t q2 = divr(a, b, NULL);
  return q1 * 10000 + q2 * 100 + r;
}

// Reversed: a fallback computation when absent, a write when present; two
// such parameters in one function, each passed null in turn.
static int32_t norm_time(int32_t secs, int32_t *days_out, int32_t *rest_out) {
  int32_t days = secs / 86400, rest = secs % 86400;
  if (rest < 0) {
    rest += 86400;
    days--;
  }
  int32_t tag = 0;
  if (!days_out) {
    tag += 1;
  } else {
    *days_out = days;
  }
  if (rest_out == NULL) tag += 2; else *rest_out = rest;
  return tag;
}

int32_t norm_days(int32_t secs) {
  int32_t d = 0;
  int32_t t = norm_time(secs, &d, NULL);
  return d * 10 + t;
}

int32_t norm_rest(int32_t secs) {
  int32_t r = 0;
  int32_t t = norm_time(secs, NULL, &r);
  return r * 10 + t;
}

int32_t norm_none(int32_t secs) {
  return norm_time(secs, NULL, NULL);
}

// The else branch aborts or overflows: only when the pointer is null.
static int32_t checked(int32_t a, int32_t *out) {
  if (out != 0) {
    *out = a;
  } else {
    if (a < 0) abort();
    a = a * 2;
  }
  return a;
}

int32_t checked_with(int32_t a) {
  int32_t o = 0;
  int32_t r = checked(a, &o);
  return r + o;
}

int32_t checked_without(int32_t a) {
  return checked(a, NULL);
}

// An unassigned local passed: written on both paths when present.
static void classify(int32_t v, int32_t *sign) {
  if (!sign) return; else *sign = v < 0 ? -1 : v > 0;
}

int32_t sign_of(int32_t v) {
  int32_t s;
  classify(v, &s);
  classify(v, NULL);
  return s;
}

// Formerly a rejection program.
static int set(int a, int *p) {
  if (p) *p = a; else a = 0;
  return a;
}
int tw_else(int a) { int x = 1; int u = set(a, &x); int v = set(a, NULL); return u + v + x; }

// lhl-case: divr_both [7,2]
// lhl-case: divr_both [8,3]
// lhl-case: divr_both [-7,2]
// lhl-case: divr_both [7,0]
// lhl-case: divr_both [-2147483648,-1]
// lhl-case: divr_both [1073741824,2147483647]
// lhl-case: norm_days [90000]
// lhl-case: norm_days [-1]
// lhl-case: norm_days [0]
// lhl-case: norm_rest [90000]
// lhl-case: norm_rest [-1]
// lhl-case: norm_none [5]
// lhl-case: norm_none [-5]
// lhl-case: checked_with [-3]
// lhl-case: checked_with [5]
// lhl-case: checked_without [5]
// lhl-case: checked_without [-3]
// lhl-case: checked_without [1073741824]
// lhl-case: checked_with [1073741824]
// lhl-case: sign_of [-4]
// lhl-case: sign_of [0]
// lhl-case: sign_of [9]
// lhl-case: tw_else [3]
// lhl-case: tw_else [0]
