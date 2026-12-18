// Walked pointer parameters stepped (README, "Pointer walks"): `*p++`,
// `*--p`, `p++;`, `p += k;`, `p -= k;`, a block routine copying a source
// block's saturating absolute values to a destination block, also in place
// (the same array as source and destination, read in lockstep before each
// write: `walk_in_place`). Every step is checked to stay within the
// object (one past the end is a valid pointer, C17 6.5.6p8), every access
// against the object: a wrong length is `ub` where the sanitized build
// reports it. Also a former rejection program.
#include <stdint.h>
#include <stdlib.h>

// Saturating absolute value of each Q31 sample of a block.
static void abs_q31(const int32_t *pSrc, int32_t *pDst, uint32_t blockSize) {
  uint32_t blkCnt = blockSize;
  int32_t in;
  while (blkCnt > 0U) {
    in = *pSrc++;
    *pDst++ = (in > 0) ? in : (in == INT32_MIN ? INT32_MAX : -in);
    blkCnt--;
  }
}

int32_t abs_block(int32_t a0, int32_t a1, uint32_t n) {
  int32_t s[3] = {a0, a1, -3};
  int32_t d[3] = {0, 0, 0};
  abs_q31(s, d, n);
  return d[0] + d[1] * 2 + d[2] * 4;
}

int32_t abs_in_place(int32_t a0, int32_t a1, uint32_t n) {
  int32_t s[3] = {a0, a1, -3};
  abs_q31(s, s, n);
  return s[0] + s[1] * 2 + s[2] * 4;
}

// From an interior offset, in place.
int32_t abs_tail(int32_t a1, uint32_t n) {
  int32_t s[3] = {-1, a1, -3};
  abs_q31(&s[1], &s[1], n);
  return s[0] * 100 + s[1] * 10 + s[2];
}

// Two reads per write, in place: each output element is written after
// both its inputs were read.
static void pair_sum(const int32_t *in, int32_t *out, int32_t n) {
  while (n > 0) {
    int32_t x = *in++;
    int32_t y = *in++;
    *out++ = x + y;
    n--;
  }
}

int32_t pairs(int32_t n) {
  int32_t a[4] = {1, 2, 3, 4};
  pair_sum(a, a, n);
  return a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3];
}

// Backwards from one past the end.
static int32_t digits_back(const int32_t *p, int32_t n) {
  int32_t s = 0;
  p += n;
  while (n > 0) {
    int32_t v = *--p;
    s = s * 10 + v;
    n--;
  }
  return s;
}

int32_t back(int32_t n) {
  int32_t a[3] = {1, 2, 3};
  return digits_back(a, n);
}

// p++ and p -= k as statements, then an index.
static int32_t skip(const int32_t *p, int32_t k, int32_t i) {
  p++;
  p += k;
  p -= 1;
  return p[i];
}

int32_t skipped(int32_t k, int32_t i) {
  int32_t a[4] = {10, 20, 30, 40};
  return skip(a, k, i);
}

// A walked pointer stepped and passed on: the callee sees its offset.
static int32_t first(const int32_t *p) { return p[0]; }

static int32_t second(const int32_t *p) {
  p++;
  return first(p);
}

int32_t stepped_array(int32_t x) {
  int32_t a[2] = {x, x + 1};
  return second(a);
}

// The scalar's second() reads one past its end: undefined.
int32_t passed_stepped(int32_t x) {
  int32_t a[2] = {x, x + 1};
  int32_t r = second(a);
  int32_t q = second(&x);
  return r * 100 + q;
}

// Writes through a stepped pointer, then abort: the caller sees nothing.
static void zero_until(int32_t *p, int32_t n) {
  while (n > 0) {
    if (*p == 0) abort();
    *p++ = 0;
    n--;
  }
}

int32_t zeroed(int32_t x, int32_t n) {
  int32_t a[3] = {5, x, 7};
  zero_until(a, n);
  return a[0] + a[1] + a[2];
}

// Formerly a rejection program: one past the end
// of a scalar, never dereferenced.
static void set(int32_t *p) { p++; }

int32_t incr(int32_t a) {
  set(&a);
  return a;
}

// lhl-case: abs_block [-5, 7, 3]
// lhl-case: abs_block [-2147483648, 1, 2]
// lhl-case: abs_block [1, 1, 4]
// lhl-case: abs_block [1, 1, 0]
// lhl-case: abs_in_place [-5, 7, 3]
// lhl-case: abs_in_place [-2147483648, -1, 2]
// lhl-case: abs_in_place [1, -2, 4]
// lhl-case: abs_tail [-9, 2]
// lhl-case: abs_tail [-9, 3]
// lhl-case: pairs [2]
// lhl-case: pairs [1]
// lhl-case: pairs [3]
// lhl-case: back [3]
// lhl-case: back [0]
// lhl-case: back [4]
// lhl-case: skipped [0, 0]
// lhl-case: skipped [2, 1]
// lhl-case: skipped [3, 0]
// lhl-case: skipped [3, -1]
// lhl-case: skipped [4, 0]
// lhl-case: skipped [-1, 0]
// lhl-case: skipped [-2, 0]
// lhl-case: stepped_array [3]
// lhl-case: passed_stepped [3]
// lhl-case: zeroed [6, 3]
// lhl-case: zeroed [0, 3]
// lhl-case: zeroed [6, 4]
// lhl-case: incr [7]
