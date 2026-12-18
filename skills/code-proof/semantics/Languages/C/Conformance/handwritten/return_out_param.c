// A function returning its own out-parameter pointer (`struct bd *conv(t,
// struct bd *buf) { ...; return buf; }`, the shape of a C library's
// reentrant time conversion): the result is the caller's own object, which
// it already has, so a caller that discards the result (or returns it on
// from a function returning the same out-parameter) sees exactly the
// copy-out. Every return gives the same parameter; on some paths through
// another such function.
#include <stdint.h>
#include <stdlib.h>

struct bd { int32_t sec, min, hour, days; };

static struct bd *split(int64_t t, struct bd *out) {
  int64_t d = t / 86400, r = t % 86400;
  if (r < 0) { r += 86400; d -= 1; }
  out->days = (int32_t)d;
  out->hour = (int32_t)(r / 3600);
  out->min = (int32_t)(r / 60 % 60);
  out->sec = (int32_t)(r % 60);
  return out;
}

// Returns the same object through split on one path, directly on another.
static struct bd *split_checked(int64_t t, struct bd *out) {
  if (t > 4102444800) {
    out->days = -1;
    return out;
  }
  return split(t, out);
}

// A scalar out-parameter returned; passed on from the caller's pointer.
static int32_t *bump(int32_t *n, int32_t by) {
  *n += by;
  return n;
}

static void bump_twice(int32_t *n) {
  bump(n, 1);
  (void)bump(n, 2);
}

// Abort after the write: the result is never used.
static struct bd *must_split(int64_t t, struct bd *out) {
  if (t < 0) abort();
  return split(t, out);
}

int32_t day_of(int64_t t) {
  struct bd b = { 0, 0, 0, 0 };
  split(t, &b);
  return b.days * 100000 + b.hour * 3600 + b.min * 60 + b.sec;
}

int32_t checked(int64_t t) {
  struct bd b = { 0, 0, 0, 0 };
  (void)split_checked(t, &b);
  return b.days;
}

int32_t bumps(int32_t x) {
  int32_t n = x;
  bump_twice(&n);
  bump(&n, 10);
  return n;
}

int32_t must(int64_t t) {
  struct bd b = { 0, 0, 0, 0 };
  must_split(t, &b);
  return b.hour;
}

// lhl-case: day_of [0]
// lhl-case: day_of [86399]
// lhl-case: day_of [-1]
// lhl-case: day_of [1700000000]
// lhl-case: day_of [185542587187199]
// lhl-case: day_of [185542587187200]
// lhl-case: checked [1700000000]
// lhl-case: checked [4102444801]
// lhl-case: checked [-86401]
// lhl-case: bumps [5]
// lhl-case: bumps [2147483634]
// lhl-case: bumps [2147483635]
// lhl-case: must [7200]
// lhl-case: must [-1]
