// End pointers declared without an initializer (README, "Pointer walks"):
// `const T *end;`, then exactly one `end = p + n;` as a statement of the
// function's outermost block, after an early return, before every use.
// The same rules as `const T *end = p + n;`: forming `p + n` past one past
// the end is undefined (C17 6.5.6p8), comparisons and differences are of
// offsets into one array (6.5.8p5, 6.5.6p9); a read of `end` before the
// assignment is rejected (`check_assigned`).
#include <stdint.h>

// A bounded scan after an early return: the count of bytes up to the first
// byte above `lim`, stepping by one while `s + 1 <= end`.
static int32_t run_len(const uint8_t *s, long n, int32_t lim, int32_t *out) {
  const uint8_t *end;
  if (n < 1) return 0;
  end = s + n;
  int32_t k = 0;
  while (s < end && *s <= lim) {
    if (s + 1 > end) return -1;
    s++;
    k++;
  }
  *out = (int32_t)(end - s);
  return k;
}

int64_t runs(int32_t a, int32_t b, int32_t c, long n, int32_t lim) {
  uint8_t v[3] = {(uint8_t)a, (uint8_t)b, (uint8_t)c};
  int32_t rest = -7;
  int32_t k = run_len(v, n, lim, &rest);
  return (int64_t)k * 1000 + rest;
}

// `n + p` and `p - k` forms, a `*const`-less `T *` end, and a difference
// with `end` on both sides.
static int32_t back_sum(int32_t *p, int32_t n, int32_t k) {
  int32_t *end;
  int32_t s = 0;
  end = n + p;
  p += n;
  if (p - k < end && end - (p - k) <= n) s = p[-k];
  return s + (int32_t)(end - end);
}

int32_t backs(int32_t a, int32_t b, int32_t c, int32_t n, int32_t k) {
  int32_t v[3] = {a, b, c};
  return back_sum(v, n, k);
}

// lhl-case: runs [1,2,3,3,5]
// lhl-case: runs [1,9,3,3,5]
// lhl-case: runs [9,1,1,3,5]
// lhl-case: runs [1,2,3,2,5]
// lhl-case: runs [1,2,3,0,5]
// lhl-case: runs [1,2,3,-1,5]
// lhl-case: runs [1,2,3,4,5]
// lhl-case: runs [1,2,3,1,0]
// lhl-case: backs [1,2,3,3,1]
// lhl-case: backs [1,2,3,3,3]
// lhl-case: backs [1,2,3,3,0]
// lhl-case: backs [1,2,3,2,2]
// lhl-case: backs [1,2,3,4,1]

// Formerly a rejection program.
static int s1(const int *p, int n) {
  const int *end;
  end = p + n;
  return p[0] + (p < end);
}
int ea(int i) { int a[2] = {i, 2}; return s1(a, 2); }

// lhl-case: ea [5]
// lhl-case: ea [-1]
