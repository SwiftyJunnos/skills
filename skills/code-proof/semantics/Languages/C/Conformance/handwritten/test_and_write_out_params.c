// A nullable out-parameter written only by test-and-write guards
// `if (p) *p = e;`: the callee takes a "present" flag; with NULL (or 0, or
// `(T *)0`) every guarded write is skipped, with &x copy-in/copy-out as for
// any out-parameter. The two nullable shapes may share a function: guarded
// writes on a fast path, then `if (!p) p = &d;` with `d` declared among
// other locals (reject/tw_*.c for the near misses).
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

typedef unsigned long long du_int;

// Several write sites, early returns, nested ifs: the shape of a 64-bit
// division with an optional remainder.
static du_int udivmod(du_int a, du_int b, du_int *rem) {
  if (b == 0) {
    if (rem) *rem = a;
    return 0;
  }
  if (a < b) {
    if (rem != NULL) {
      *rem = a;
    }
    return 0;
  }
  if ((b & (b - 1)) == 0) {
    if (b == 1) {
      if (rem) *rem = 0;
      return a;
    }
    if (rem) *rem = a & (b - 1);
    return a >> __builtin_ctzll(b);
  }
  du_int q = a / b;
  if (rem != 0) *rem = a - q * b;
  return q;
}

// A 128-by-64 division's shape: the remainder written once, after a check
// that aborts.
static uint64_t div128(uint64_t hi, uint64_t lo, uint64_t d, uint64_t *r) {
  if (hi >= d) abort();
  unsigned __int128 n = ((unsigned __int128)hi << 64) | lo;
  uint64_t q = (uint64_t)(n / d);
  if (r) *r = (uint64_t)(n - (unsigned __int128)q * d);
  return q;
}

struct pair { int32_t a; int32_t b; };

// A struct pointee; the write in a loop.
static int32_t sums(int32_t n, struct pair *out) {
  int32_t s = 0;
  for (int32_t i = 1; i <= n; i++) {
    s += i;
    struct pair p = {i, s};
    if (out) {
      *out = p;
    }
  }
  return s;
}

// Passed on to a test-and-write parameter (never null there: the caller's
// `&x`).
static du_int udiv_rem(du_int a, du_int b, du_int *rem) {
  return udivmod(a, b, rem) + 1;
}

// Both shapes: a fast path writing through a test-and-write guard, then a
// fallback guard with its local declared among others, then plain writes.
static int64_t year_secs(int64_t year, int32_t *is_leap) {
  if (year - 2 <= 136) {
    int32_t y = (int32_t)year;
    int32_t leaps = (y - 68) >> 2;
    if (!((y - 68) & 3)) {
      leaps--;
      if (is_leap) *is_leap = 1;
    } else if (is_leap) *is_leap = 0;
    return 31536000 * (int64_t)(y - 70) + 86400 * (int64_t)leaps;
  }
  int32_t cycles, centuries, leaps, rem, dummy;
  if (!is_leap) is_leap = &dummy;
  cycles = (int32_t)((year - 100) / 400);
  rem = (int32_t)((year - 100) % 400);
  if (rem < 0) {
    cycles--;
    rem += 400;
  }
  if (!rem) {
    *is_leap = 1;
    centuries = 0;
    leaps = 0;
  } else {
    if (rem >= 200) {
      if (rem >= 300) centuries = 3, rem -= 300;
      else centuries = 2, rem -= 200;
    } else {
      if (rem >= 100) centuries = 1, rem -= 100;
      else centuries = 0;
    }
    if (!rem) {
      *is_leap = 0;
      leaps = 0;
    } else {
      leaps = rem / 4;
      rem %= 4;
      *is_leap = !rem;
    }
  }
  leaps += 97 * cycles + 24 * centuries - *is_leap;
  return (year - 100) * 31536000LL + leaps * 86400LL + 946684800 + 86400;
}

// The guarded write's value is undefined for b == 0: with NULL it is never
// evaluated.
static int32_t safe_div(int32_t a, int32_t b, int32_t *rem) {
  if (b == 0) return 0;
  if (rem) *rem = a % b;
  return a / b;
}

// A guarded write, then a fallback with an initializer read by `*p += 1`:
// with NULL the read sees the fallback's 100, never the skipped write.
static int32_t bump(int32_t a, int32_t *p) {
  if (p) *p = a;
  int32_t d = 100;
  if (p == NULL) p = &d;
  *p += 1;
  return *p;
}

int32_t div_null(int32_t a, int32_t b) {
  return safe_div(a, b, NULL);
}

int32_t div_rem(int32_t a, int32_t b) {
  int32_t r = 0;
  int32_t q = safe_div(a, b, &r);
  return q * 1000 + r;
}

int32_t bumps(int32_t a) {
  int32_t x = 5;
  int32_t n = bump(a, NULL);
  int32_t m = bump(a, &x);
  return n * 1000000 + m * 1000 + x;
}

du_int quot(du_int a, du_int b) {
  return udivmod(a, b, NULL);
}

du_int quot_zero(du_int a, du_int b) {
  return udivmod(a, b, 0);
}

du_int quot_cast(du_int a, du_int b) {
  return udivmod(a, b, (du_int *)0);
}

du_int rem_of(du_int a, du_int b) {
  du_int r = 7;
  du_int q = udivmod(a, b, &r);
  return q * 1000 + r;
}

// The remainder of an unassigned local: written on every path.
du_int rem_uninit(du_int a, du_int b) {
  du_int r;
  udivmod(a, b, &r);
  return r;
}

du_int rem_passed_on(du_int a, du_int b) {
  du_int r = 0;
  du_int q = udiv_rem(a, b, &r);
  return q + r;
}

uint64_t q128(uint64_t hi, uint64_t lo, uint64_t d) {
  return div128(hi, lo, d, NULL);
}

uint64_t r128(uint64_t hi, uint64_t lo, uint64_t d) {
  uint64_t r = 0;
  div128(hi, lo, d, &r);
  return r;
}

int32_t pair_sum(int32_t n) {
  struct pair p = {-1, -1};
  int32_t s = sums(n, &p);
  int32_t t = sums(n, NULL);
  return s + p.a * 1000 + p.b + t;
}

int64_t secs(int64_t year) {
  return year_secs(year, NULL);
}

int64_t secs_leap(int64_t year) {
  int32_t leap = 5;
  int64_t s = year_secs(year, &leap);
  return s * 10 + leap;
}

// A fast-path year leaves `leap` alone only if the guard is not taken: with
// &leap it is always written.
int32_t leap_of(int64_t year) {
  int32_t leap;
  year_secs(year, &leap);
  return leap;
}

// lhl-case: div_null [7,2]
// lhl-case: div_null [7,0]
// lhl-case: div_null [-2147483648,-1]
// lhl-case: div_rem [7,2]
// lhl-case: div_rem [-7,2]
// lhl-case: div_rem [-2147483648,-1]
// lhl-case: bumps [3]
// lhl-case: bumps [2147483647]
// lhl-case: quot [100,7]
// lhl-case: quot [100,0]
// lhl-case: quot [5,9]
// lhl-case: quot [1000,1]
// lhl-case: quot [1000,16]
// lhl-case: quot [18446744073709551615,3]
// lhl-case: quot_zero [99,10]
// lhl-case: quot_cast [99,10]
// lhl-case: rem_of [100,7]
// lhl-case: rem_of [100,0]
// lhl-case: rem_of [5,9]
// lhl-case: rem_of [1000,1]
// lhl-case: rem_of [1000,16]
// lhl-case: rem_of [18446744073709551615,10]
// lhl-case: rem_uninit [17,5]
// lhl-case: rem_uninit [17,0]
// lhl-case: rem_uninit [17,4]
// lhl-case: rem_passed_on [50,8]
// lhl-case: rem_passed_on [50,7]
// lhl-case: q128 [1,0,3]
// lhl-case: q128 [5,5,5]
// lhl-case: r128 [1,0,3]
// lhl-case: r128 [0,12345,0]
// lhl-case: pair_sum [4]
// lhl-case: pair_sum [0]
// lhl-case: pair_sum [70000]
// lhl-case: secs [2000]
// lhl-case: secs [1970]
// lhl-case: secs [2100]
// lhl-case: secs_leap [2000]
// lhl-case: secs_leap [1972]
// lhl-case: secs_leap [2100]
// lhl-case: secs_leap [2400]
// lhl-case: secs_leap [2401]
// lhl-case: secs_leap [-400]
// lhl-case: secs_leap [9223372036854775807]
// lhl-case: leap_of [1996]
// lhl-case: leap_of [1999]
// lhl-case: leap_of [2104]
