// The same object as an out-argument and as a by-value argument of one
// call (`add(v, &v, w)`): C evaluates every argument before the call (C17
// 6.5.2.2p10) and a by-value parameter is a fresh object, so the callee
// sees the value from before the call while it writes the object through
// its pointer. Whole structs, a field out-argument with its struct by value,
// a scalar, the result used, a field read in another argument, an
// accumulate-in-place loop, ub and abort after the write.
#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>

struct v3 { int32_t i, j, k; };

// Writes *out field by field, reading a and b afterwards: if a or b aliased
// *out, the later fields would see the new values.
static void add(struct v3 a, struct v3 *out, struct v3 b) {
  out->i = a.i + b.i;
  out->j = a.j + b.i;
  out->k = a.k + a.i + b.k;
}

static int32_t scale(int32_t *x, int32_t by, int32_t old) {
  *x = by * 2;
  *x += old;
  return old - by;
}

static void set_k(struct v3 v, int32_t *k) {
  *k = v.i;
  *k += v.k * 10;
}

static void must_pos(int32_t *x, int32_t v) {
  *x = v;
  if (v < 0) abort();
}

int32_t self_add(int32_t x, int32_t y, int32_t z) {
  struct v3 v = { x, y, z };
  add(v, &v, v);
  return v.i * 10000 + v.j * 100 + v.k;
}

int32_t first_only(int32_t x) {
  struct v3 v = { x, 1, 2 }, w = { 3, 4, 5 };
  add(v, &v, w);
  return v.i + v.j + v.k;
}

int32_t scalar(int32_t x, int32_t by) {
  int32_t r = scale(&x, by, x);
  return r * 1000 + x;
}

int32_t field_out(int32_t a, int32_t c) {
  struct v3 v = { a, 0, c };
  set_k(v, &v.k);
  return v.k;
}

int32_t field_arg(int32_t x) {
  struct v3 v = { x, 7, 9 };
  int32_t r = scale(&v.j, v.i, v.k);
  return r + v.j;
}

int32_t accumulate(int32_t n) {
  struct v3 acc = { 0, 0, 0 }, one = { 1, 2, 3 };
  for (int32_t t = 0; t < n; t++)
    add(acc, &acc, one);
  return acc.i + acc.j + acc.k;
}

int32_t overflow(int32_t x) {
  struct v3 v = { x, x, x };
  add(v, &v, v);
  return v.k;
}

int32_t aborts(int32_t v) {
  int32_t x = 5;
  must_pos(&x, v);
  return x;
}

// lhl-case: self_add [1, 2, 3]
// lhl-case: self_add [-5, 7, 11]
// lhl-case: first_only [10]
// lhl-case: scalar [4, 3]
// lhl-case: scalar [-2, 0]
// lhl-case: field_out [3, 4]
// lhl-case: field_out [-1, 100]
// lhl-case: field_arg [6]
// lhl-case: accumulate [0]
// lhl-case: accumulate [5]
// lhl-case: overflow [1000000000]
// lhl-case: overflow [3]
// lhl-case: aborts [-1]
// lhl-case: aborts [8]
