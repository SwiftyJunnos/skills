// A function returning either NULL or its own out-parameter pointer (the
// shape of a reentrant time conversion that fails on overflow: `struct bd
// *conv(t, struct bd *buf)` returning NULL or buf). The result is one bit,
// whether it is non-null, plus the caller's own object: callers test it
// against NULL and otherwise use the object they passed. Writes made
// before a NULL return stay visible to the caller, as in C.
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

struct bd { int32_t days, hour, min, sec; };

static struct bd *split(int64_t t, struct bd *out) {
  out->days = -1;
  if (t < 0) return NULL;
  int64_t d = t / 86400;
  if (d > 2147483647) return 0;
  int64_t r = t % 86400;
  out->days = (int32_t)d;
  out->hour = (int32_t)(r / 3600);
  out->min = (int32_t)(r / 60 % 60);
  out->sec = (int32_t)(r % 60);
  return out;
}

// Forwards split's result on one path, returns NULL or out on others.
static struct bd *split_capped(int64_t t, int64_t cap, struct bd *out) {
  if (t > cap) return NULL;
  if (cap == 0) {
    out->days = 0;
    return out;
  }
  return split(t, out);
}

int32_t hour_of(int64_t t) {
  struct bd b = { 0, 0, 0, 0 };
  if (split(t, &b) == NULL) return -1000 + b.days;
  return b.hour * 100 + b.min;
}

int32_t capped(int64_t t, int64_t cap) {
  struct bd b = { 5, 5, 5, 5 };
  if (!split_capped(t, cap, &b)) return -b.days - b.hour * 10;
  return b.days;
}

// The result as a condition and as `!= NULL`, `NULL ==` and `?:`; the
// object used after both outcomes.
int32_t tests(int64_t t) {
  struct bd b = { 0, 0, 0, 0 };
  int32_t r = 0;
  if (split(t, &b)) r += 1;
  _Bool ok = split(t, &b) != NULL;
  r += ok * 10;
  if (NULL == split(t, &b)) r += 100;
  r += split(t, &b) ? 1000 : 0;
  return r + b.sec * 10000;
}

// A scalar out-parameter; abort after the write when present.
static int32_t *checked_add(int32_t *acc, int32_t v) {
  if (v < 0) return NULL;
  *acc += v;
  return acc;
}

int32_t sum3(int32_t a, int32_t b, int32_t c) {
  int32_t s = 0;
  if (checked_add(&s, a) == NULL) return -1;
  if (checked_add(&s, b) == NULL) return -2;
  if (!checked_add(&s, c)) abort();
  return s;
}

// Discarded result: the copy-out alone.
int32_t discard(int64_t t) {
  struct bd b = { 9, 9, 9, 9 };
  split(t, &b);
  (void)split_capped(t, 10, &b);
  return b.days * 1000 + b.sec;
}

// The result converted to _Bool and returned as one.
static _Bool split_ok(int64_t t, struct bd *out) {
  _Bool ok = split(t, out);
  return ok;
}

static _Bool split_ok2(int64_t t, struct bd *out) {
  return split(t, out);
}

int32_t as_bool(int64_t t) {
  struct bd b = { 0, 0, 0, 0 };
  int32_t r = split_ok(t, &b);
  r += split_ok2(t + 3600, &b) * 10;
  return r + b.hour * 100;
}

// Formerly a rejection program.
struct bd1 { int a; };
static struct bd1 *fill(int x, struct bd1 *b) { if (x < 0) return 0; b->a = x; return b; }
int ret_null(int x) { struct bd1 t = { 0 }; fill(x, &t); return t.a; }

// lhl-case: hour_of [0]
// lhl-case: hour_of [3661]
// lhl-case: hour_of [86399]
// lhl-case: hour_of [-1]
// lhl-case: hour_of [185542587187200]
// lhl-case: hour_of [185542587273600]
// lhl-case: capped [100,50]
// lhl-case: capped [100,0]
// lhl-case: capped [100,200]
// lhl-case: capped [-5,200]
// lhl-case: capped [0,0]
// lhl-case: tests [61]
// lhl-case: tests [-61]
// lhl-case: sum3 [1,2,3]
// lhl-case: sum3 [-1,2,3]
// lhl-case: sum3 [1,-2,3]
// lhl-case: sum3 [1,2,-3]
// lhl-case: sum3 [2147483647,1,0]
// lhl-case: discard [5]
// lhl-case: discard [86405]
// lhl-case: discard [-5]
// lhl-case: as_bool [7200]
// lhl-case: as_bool [-1]
// lhl-case: as_bool [-3601]
// lhl-case: ret_null [3]
// lhl-case: ret_null [-3]
