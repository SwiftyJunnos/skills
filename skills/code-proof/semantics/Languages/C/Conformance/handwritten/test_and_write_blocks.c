// Test-and-write guards with a block body: `if (p) { ...; *p = e; ... }`,
// other statements around the one write. C runs the whole block only when
// p is non-null; the model skips the whole block when the presence flag is
// false (NULL, 0) and runs it with &x. The shape of a double-word division
// with an optional remainder: a local union's halves set, then stored
// through the pointer (reject/tw_block_*.c for the near misses).
#include <stddef.h>
#include <stdint.h>

typedef union {
  uint64_t all;
  struct { uint32_t low; uint32_t high; } s;
} udwords;

static uint64_t udivmod(uint64_t a, uint64_t b, uint64_t *rem) {
  udwords n, d, r;
  n.all = a;
  d.all = b;
  if (d.s.high == 0) {
    if (d.s.low == 0) return 0;
    if (rem) {
      r.all = n.all % d.s.low;
      *rem = r.all;
    }
    return n.all / d.s.low;
  }
  if (n.s.high < d.s.high) {
    if (rem) {
      r.s.high = n.s.high;
      r.s.low = n.s.low;
      *rem = r.all;
    }
    return 0;
  }
  if ((d.s.high & (d.s.high - 1)) == 0 && d.s.low == 0) {
    if (rem) {
      r.s.high = n.s.high & (d.s.high - 1);
      r.s.low = n.s.low;
      *rem = r.all;
    }
    return n.s.high >> __builtin_ctz(d.s.high);
  }
  uint64_t q = a / b;
  if (rem != NULL) {
    uint64_t t = q * b;
    *rem = a - t;
  }
  return q;
}

// Statements after the write, and a counter the block updates: read after
// the guard, it shows the block ran exactly when p was non-null.
static int32_t count(int32_t a, int32_t *p, int32_t *calls) {
  int32_t ran = 0;
  if (p) {
    ran = 1;
    *p = a * 3;
    ran += a;
  }
  if (calls) *calls = ran;
  return ran * 10;
}

// A block guard in a loop, a struct pointee.
struct pair { int32_t a; int32_t b; };
static int32_t sums(int32_t n, struct pair *out) {
  int32_t s = 0;
  for (int32_t i = 1; i <= n; i++) {
    s += i;
    if (out) {
      struct pair p = {i, s};
      p.b += 1;
      *out = p;
    }
  }
  return s;
}

uint64_t quot(uint64_t a, uint64_t b) { return udivmod(a, b, NULL); }
uint64_t quot_zero(uint64_t a, uint64_t b) { return udivmod(a, b, 0); }

uint64_t rem_of(uint64_t a, uint64_t b) {
  uint64_t r = 7;
  uint64_t q = udivmod(a, b, &r);
  return q * 1000 + r;
}

int32_t counts(int32_t a) {
  int32_t x = 5, c = -1, d = -2;
  int32_t n = count(a, NULL, &c);
  int32_t m = count(a, &x, &d);
  return n * 100000 + m * 1000 + x * 100 + c * 10 + d;
}

int32_t counts_null(int32_t a) {
  int32_t c = 9;
  int32_t n = count(a, NULL, NULL);
  int32_t m = count(a, NULL, &c);
  return n + m + c;
}

int32_t pair_sum(int32_t n) {
  struct pair p = {-1, -1};
  int32_t s = sums(n, &p);
  int32_t t = sums(n, NULL);
  return s + p.a * 1000 + p.b + t;
}

// lhl-case: quot [100,7]
// lhl-case: quot [100,0]
// lhl-case: quot [5,4294967296]
// lhl-case: quot [1099511640121,8589934592]
// lhl-case: quot [1099511627781,4294967299]
// lhl-case: quot [18446744073709551615,18446744073709551615]
// lhl-case: quot_zero [100,7]
// lhl-case: quot_zero [1099511640121,8589934592]
// lhl-case: rem_of [100,7]
// lhl-case: rem_of [100,0]
// lhl-case: rem_of [5,4294967296]
// lhl-case: rem_of [1099511640121,8589934592]
// lhl-case: rem_of [1099511627781,4294967299]
// lhl-case: rem_of [18446744073709551615,4294967296]
// lhl-case: rem_of [18446744073709551615,18446744073709551614]
// lhl-case: counts [3]
// lhl-case: counts [-4]
// lhl-case: counts_null [3]
// lhl-case: counts_null [2147483647]
// lhl-case: pair_sum [0]
// lhl-case: pair_sum [4]
