// `register` (C17 6.7.1p6) on locals and parameters of integer and _Bool
// types: a hint only, with no meaning but that the object's address may
// not be taken (which clang rejects). Old date and checksum routines use
// it on loop counters and accumulators.
#include <stdint.h>
#include <stdbool.h>

typedef int32_t word;

static int32_t days_before(register int32_t year) {
  register int32_t y = year - 1;
  return y * 365 + y / 4 - y / 100 + y / 400;
}

int32_t days_between(int32_t a, int32_t b) {
  register int32_t db = days_before(b);
  return db - days_before(a);
}

uint32_t checksum(uint32_t seed, register int n) {
  register uint32_t s = seed;
  register int i;
  for (i = 0; i < n; i++) {
    s = (s << 1 | s >> 31) ^ (uint32_t)i;
  }
  return s;
}

int32_t leap_count(register word from, register word to) {
  register word c = 0;
  register bool leap;
  for (register word y = from; y < to; y++) {
    leap = (y % 4 == 0 && y % 100 != 0) || y % 400 == 0;
    c += leap;
  }
  return c;
}

// The register-qualified accumulator still overflows: ub.
int32_t sum_to(register int32_t n) {
  register int32_t s = 0;
  while (n > 0) {
    s += n * n;
    n--;
  }
  return s;
}

// const register and a register _Bool parameter.
int32_t pick(register bool b, int32_t x) {
  const register int32_t k = 7;
  return b ? x + k : x - k;
}

// lhl-case: days_between [1970,2000]
// lhl-case: days_between [1,2026]
// lhl-case: days_between [2000,1999]
// lhl-case: checksum [1,0]
// lhl-case: checksum [1,10]
// lhl-case: checksum [4294967295,33]
// lhl-case: leap_count [1900,2001]
// lhl-case: leap_count [2001,1900]
// lhl-case: leap_count [-400,400]
// lhl-case: sum_to [10]
// lhl-case: sum_to [2000]
// lhl-case: sum_to [-5]
// lhl-case: pick [true,1]
// lhl-case: pick [false,1]
// lhl-case: pick [true,2147483641]
// lhl-case: pick [true,2147483647]
