// The same object passed as a `const T *` in-argument and a `T *`
// out-argument of one call (`abs_one(&x, &x)`, elementwise in place): the
// callee reads each part of `*in` before it writes that part through `out`,
// so copy-in/copy-out is C's meaning (`reads_before_write`). Scalars, whole
// structs, fields read before the field is written, elementwise loops over
// an array member indexed by the loop counter, reads of `*out` after its
// write (they see the write, as in C), ub and abort after a write.
#include <stdint.h>
#include <stdlib.h>

struct blk { int32_t a[4]; int32_t n; };
struct pt { int32_t x, y; };

// Saturating absolute value of a Q31 sample.
static void abs_one(const int32_t *in, int32_t *out) {
  int32_t v = *in;
  if (v > 0) {
    *out = v;
  } else if (v == (int32_t)0x80000000) {
    *out = 0x7FFFFFFF;
  } else {
    *out = -v;
  }
}

// Elementwise in place: each element is read before it is written, and
// later iterations touch other elements.
static void abs_block(const struct blk *in, struct blk *out) {
  for (int k = 0; k < 4; k++) {
    int32_t v = in->a[k];
    out->a[k] = v < 0 ? -v : v;
  }
  out->n = in->n + 1;
}

// A field read after another field is written: disjoint parts.
static void swap_half(const struct pt *in, struct pt *out) {
  out->x = in->x * 2;
  out->y = in->y - 1;
}

// The whole object read once, then written; the write read back via out.
static int32_t rotate(const struct pt *in, struct pt *out) {
  struct pt t = *in;
  out->x = t.y;
  out->y = t.x;
  return out->x - out->y;
}

// The read and the write in one assignment: the store follows the read.
static void inc(const int32_t *in, int32_t *out) { *out = *in + 1; }

// The write of out passes through another callee's out-parameter after
// every read of in.
static void twice(const int32_t *in, int32_t *out) {
  int32_t v = *in;
  inc(&v, out);
  *out += v;
}

// Prefix sums in place: element k is read in iteration k, before it is
// written; later reads are of later elements.
static void prefix(const struct blk *in, struct blk *out) {
  int32_t s = 0;
  for (int k = 0; k < 4; k++) {
    s += in->a[k];
    out->a[k] = s;
  }
}

static void must_pos(const int32_t *in, int32_t *out) {
  *out = *in;
  if (*out < 0) abort();
}

int32_t abs_q31(int32_t x) {
  abs_one(&x, &x);
  return x;
}

int32_t abs_sum(int32_t x, int32_t y) {
  struct blk b = { { x, y, -3, 4 }, 0 };
  abs_block(&b, &b);
  return b.a[0] + b.a[1] + b.a[2] + b.a[3] + b.n;
}

struct pt halves(int32_t x, int32_t y) {
  struct pt p = { x, y };
  swap_half(&p, &p);
  return p;
}

int32_t rot(int32_t x, int32_t y) {
  struct pt p = { x, y };
  int32_t d = rotate(&p, &p);
  return d * 1000 + p.x * 10 + p.y;
}

int32_t inc_twice(int32_t x) {
  inc(&x, &x);
  twice(&x, &x);
  return x;
}

struct blk prefix_sums(int32_t a, int32_t b) {
  struct blk v = { { a, b, a, b }, 7 };
  prefix(&v, &v);
  return v;
}

// A field of a struct as the same object for both.
int32_t field_abs(int32_t x) {
  struct pt p = { x, 5 };
  abs_one(&p.x, &p.x);
  return p.x * 100 + p.y;
}

int32_t pos(int32_t x) {
  must_pos(&x, &x);
  return x;
}

// lhl-case: abs_q31 [7]
// lhl-case: abs_q31 [-7]
// lhl-case: abs_q31 [0]
// lhl-case: abs_q31 [-2147483648]
// lhl-case: abs_q31 [2147483647]
// lhl-case: abs_sum [1,-2]
// lhl-case: abs_sum [-2147483647,0]
// lhl-case: abs_sum [-2147483648,0]
// lhl-case: abs_sum [2147483647,1]
// lhl-case: halves [3,4]
// lhl-case: halves [1073741824,0]
// lhl-case: halves [0,-2147483648]
// lhl-case: rot [1,2]
// lhl-case: rot [9,-3]
// lhl-case: rot [2147483647,-1]
// lhl-case: inc_twice [5]
// lhl-case: inc_twice [-1]
// lhl-case: inc_twice [2147483646]
// lhl-case: inc_twice [1073741823]
// lhl-case: prefix_sums [1,2]
// lhl-case: prefix_sums [-5,3]
// lhl-case: prefix_sums [2147483647,1]
// lhl-case: field_abs [-4]
// lhl-case: field_abs [-2147483648]
// lhl-case: pos [3]
// lhl-case: pos [-3]
