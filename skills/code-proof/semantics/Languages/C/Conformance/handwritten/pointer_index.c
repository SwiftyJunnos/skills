// Walked pointer parameters indexed as p[i] (README, "Pointer walks"): a
// `const T *` read and a `T *` written by index within a length, the
// caller passing a whole local array `a`, `&a[k]` (an offset into it) or
// `&x` (an array of one element). Every access is checked against the
// object passed, not the length argument: a wrong length or index is `ub`
// exactly where the sanitized build reports it. Also struct elements, `*p`
// and `p->m` of a walked pointer, a walked pointer passed on, abort and
// signed overflow after a write, and two former rejection programs.
#include <stdint.h>
#include <stdlib.h>

struct pt { int32_t x, y; };

static int32_t sum(const int32_t *p, int32_t n) {
  int32_t s = 0;
  for (int32_t i = 0; i < n; i++) s += p[i];
  return s;
}

static void fill(int32_t *p, int32_t n, int32_t v) {
  for (int32_t i = 0; i < n; i++) p[i] = v + i;
}

// Sum of a whole array after filling a part of it from offset k.
int32_t fill_at(int32_t n, int32_t k) {
  int32_t a[4] = {1, 2, 3, 4};
  fill(&a[k], n, 10);
  return sum(a, 4);
}

// A scalar as an array of one element.
int32_t scalar(int32_t x, int32_t n) {
  fill(&x, n, 5);
  return sum(&x, 1);
}

static int32_t at(const int32_t *p, int64_t i) { return p[i]; }
static int32_t at_u(const int32_t *p, uint32_t i) { return p[i]; }

// Negative indices from an interior offset.
int32_t from_mid(int64_t i) {
  int32_t a[5] = {1, 2, 3, 4, 5};
  return at(&a[2], i);
}

int32_t unsigned_index(uint32_t i) {
  int32_t a[3] = {7, 8, 9};
  return at_u(a, i);
}

static int32_t sx(const struct pt *p, int32_t i) { return p[i].x * 10 + p->y; }
static void set_y(struct pt *p, int32_t i, int32_t v) { p[i].y = v; (*p).x += 1; }

int32_t pt_param(struct pt s, int32_t i) { return sx(&s, i); }

int32_t pt_array(int32_t i, int32_t v) {
  struct pt a[2] = {{1, 2}, {3, 4}};
  set_y(a, i, v);
  return a[0].x * 1000 + a[0].y * 100 + a[1].x * 10 + a[1].y;
}

// A walked pointer passed on keeps its offset.
static int32_t pass(const int32_t *p, int64_t i) {
  int32_t h = p[0];
  return at(p, i) + h;
}

int32_t passed_on(int64_t i) {
  int32_t a[3] = {5, 6, 7};
  return pass(&a[1], i);
}

// A byte buffer read within a length.
static int32_t byte_at(const uint8_t *s, int32_t n, int32_t i) { return i < n ? s[i] : -1; }

int32_t bytes(int32_t n, int32_t i) {
  uint8_t s[4] = {200, 1, 2, 3};
  return byte_at(s, n, i);
}

// Writes through a walked pointer passed on, then abort or overflow: the
// caller never sees the writes.
static void scale(int32_t *p, int32_t n, int32_t m) {
  for (int32_t i = 0; i < n; i++) {
    p[i] *= m;
    if (p[i] == 0) abort();
  }
}

static void scale_on(int32_t *p, int32_t n, int32_t m) {
  p[0] += 1;
  scale(p, n, m);
}

int32_t scaled(int32_t m) {
  int32_t a[3] = {1, 2, 3};
  scale_on(a, 3, m);
  return a[0] * 10000 + a[1] * 100 + a[2];
}

// `*p` of a walked pointer reads the element at its offset.
static int32_t head(const int32_t *p, int32_t i) { return *p * 100 + p[i]; }

int32_t deref_mid(int32_t k, int32_t i) {
  int32_t a[3] = {4, 5, 6};
  return head(&a[k], i);
}

// The programs of the removed rejection programs.
static void set0(int32_t *p) { p[0] = 1; }

int32_t set_scalar(int32_t a) {
  set0(&a);
  return a;
}

static int32_t first(const int32_t *items, int32_t n) {
  return n > 0 ? items[0] : 0;
}

int32_t first_of(int32_t n, int32_t x) {
  int32_t a[2] = {x, 0};
  int32_t r = first(a, n);
  return r + first(&a[1], n);
}

// lhl-case: fill_at [2, 0]
// lhl-case: fill_at [2, 2]
// lhl-case: fill_at [2, 3]
// lhl-case: fill_at [0, 4]
// lhl-case: fill_at [1, 4]
// lhl-case: fill_at [0, 5]
// lhl-case: fill_at [0, -1]
// lhl-case: fill_at [4, 0]
// lhl-case: fill_at [5, 0]
// lhl-case: scalar [1, 1]
// lhl-case: scalar [2, 1]
// lhl-case: scalar [0, 0]
// lhl-case: from_mid [0]
// lhl-case: from_mid [-2]
// lhl-case: from_mid [2]
// lhl-case: from_mid [-3]
// lhl-case: from_mid [3]
// lhl-case: unsigned_index [2]
// lhl-case: unsigned_index [3]
// lhl-case: pt_param [[4, 5], 0]
// lhl-case: pt_param [[4, 5], 1]
// lhl-case: pt_array [1, 9]
// lhl-case: pt_array [0, 9]
// lhl-case: pt_array [2, 9]
// lhl-case: passed_on [1]
// lhl-case: passed_on [-1]
// lhl-case: passed_on [2]
// lhl-case: passed_on [-2]
// lhl-case: bytes [4, 0]
// lhl-case: bytes [4, 3]
// lhl-case: bytes [5, 4]
// lhl-case: bytes [4, 4]
// lhl-case: scaled [2]
// lhl-case: scaled [0]
// lhl-case: scaled [1073741824]
// lhl-case: scaled [-1]
// lhl-case: deref_mid [1, 1]
// lhl-case: deref_mid [2, 0]
// lhl-case: deref_mid [3, -1]
// lhl-case: deref_mid [2, 1]
// lhl-case: set_scalar [7]
// lhl-case: first_of [1, 3]
// lhl-case: first_of [0, 3]
