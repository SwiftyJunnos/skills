// End pointers of walked byte buffers (README, "Pointer walks"): `const
// uint8_t *end = str + len;`, then `str + k > end`, `str < end` and
// `end - str`. Both point into (or one past) the same array, so a
// comparison or difference is one of their offsets (C17 6.5.8p5,
// 6.5.6p9); forming `str + len` past one past the end is undefined
// (6.5.6p8) and the model checks it, as it checks `str + k`.
#include <stdint.h>

static int32_t cont(uint8_t b) { return (b & 0xC0) == 0x80; }

// One code point from str[0..len-1] (len < 0: up to a NUL), bounded by an
// end pointer; returns the bytes consumed or a negative error.
static long next_cp(const uint8_t *str, long len, int32_t *dst) {
  const uint8_t *end = str + (len < 0 ? 4 : len);
  *dst = -1;
  if (str >= end) return 0;
  int32_t uc = *str;
  if (uc < 0x80) { *dst = uc; return 1; }
  if (uc < 0xC2) return -3;
  if (uc < 0xE0) {
    if (str + 1 >= end || !cont(str[1])) return -3;
    *dst = ((uc & 0x1F) << 6) | (str[1] & 0x3F);
    return 2;
  }
  if (uc < 0xF0) {
    if (str + 2 >= end || !cont(str[1]) || !cont(str[2])) return -3;
    *dst = ((uc & 0x0F) << 12) | ((str[1] & 0x3F) << 6) | (str[2] & 0x3F);
    return 3;
  }
  if (str + 3 >= end || !cont(str[1]) || !cont(str[2]) || !cont(str[3])) return -3;
  *dst = ((uc & 0x07) << 18) | ((str[1] & 0x3F) << 12) | ((str[2] & 0x3F) << 6) | (str[3] & 0x3F);
  return 4;
}

int64_t dec(int32_t b0, int32_t b1, int32_t b2, int32_t b3, long len) {
  uint8_t s[4] = {(uint8_t)b0, (uint8_t)b1, (uint8_t)b2, (uint8_t)b3};
  int32_t cp = 0;
  long n = next_cp(s, len, &cp);
  return n * 10000000 + cp;
}

// A walk to the end: `while (p < end) s += *p++;`, the remaining count
// `end - p` after a step, `p != end`, `end > p`, `p + k <= end`.
static long sum_to_end(const uint8_t *p, long n, long skip) {
  const uint8_t *const end = p + n;
  long s = 0;
  if (p + skip <= end) p += skip;
  long left = end - p;
  while (p < end) s += *p++;
  if (p != end || !(end >= p)) return -1;
  return s * 100 + left;
}

int64_t sum8(int32_t a, int32_t b, long n, long skip) {
  uint8_t v[8] = {(uint8_t)a, (uint8_t)b, 3, 4, 5, 6, 7, 8};
  return sum_to_end(v, n, skip);
}

// A backward walk from the end: `end - k` and `p - 1 >= start`-style
// tests written as offsets from p.
static int32_t last_nonzero(const int32_t *p, int32_t n) {
  const int32_t *end = p + n;
  int32_t i = 0;
  while (p + i < end && p[i] != 0) i++;
  if (end - p == i) return -1;
  return i;
}

int32_t first_zero(int32_t a, int32_t b, int32_t c, int32_t n) {
  int32_t v[3] = {a, b, c};
  return last_nonzero(v, n);
}

// `p - k` against the end pointer after stepping p to the end.
static int32_t before_end(const int32_t *p, int32_t n, int32_t k) {
  const int32_t *end = p + n;
  p += n;
  if (p - k < end) return p[-k];
  return -1;
}

int32_t back_k(int32_t a, int32_t b, int32_t c, int32_t k) {
  int32_t v[3] = {a, b, c};
  return before_end(v, 3, k);
}

// A scalar as an array of one element (&x): end one past it.
int32_t one(int32_t x, int32_t n) {
  int32_t cnt = 0;
  return last_nonzero(&x, n) + cnt;
}

// Formerly a rejection program.
static int ec(const int *p, int n) { const int *end = p + n; int s = 0; while (p < end) s += *p++; return s; }
int end_walk(int i) { int a[2] = {i, 2}; return ec(a, 2); }

// lhl-case: end_walk [5]
// lhl-case: end_walk [2147483646]
// lhl-case: dec [65,0,0,0,1]
// lhl-case: dec [65,0,0,0,0]
// lhl-case: dec [195,169,0,0,2]
// lhl-case: dec [195,169,0,0,1]
// lhl-case: dec [226,130,172,0,3]
// lhl-case: dec [226,130,172,0,2]
// lhl-case: dec [240,159,152,128,4]
// lhl-case: dec [240,159,152,128,3]
// lhl-case: dec [240,159,152,128,-1]
// lhl-case: dec [128,0,0,0,1]
// lhl-case: sum8 [1,2,8,0]
// lhl-case: sum8 [1,2,8,3]
// lhl-case: sum8 [1,2,8,8]
// lhl-case: sum8 [1,2,0,0]
// lhl-case: sum8 [1,2,9,0]
// lhl-case: sum8 [1,2,4,-1]
// lhl-case: first_zero [1,2,0,3]
// lhl-case: first_zero [1,2,3,3]
// lhl-case: first_zero [0,2,3,3]
// lhl-case: first_zero [1,2,3,2]
// lhl-case: first_zero [1,2,3,4]
// lhl-case: back_k [1,2,3,0]
// lhl-case: back_k [1,2,3,1]
// lhl-case: back_k [1,2,3,3]
// lhl-case: back_k [1,2,3,4]
// lhl-case: one [0,1]
// lhl-case: one [5,1]
// lhl-case: one [5,2]
