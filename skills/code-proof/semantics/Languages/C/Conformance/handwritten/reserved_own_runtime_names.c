// lhl-implementation
// Reserved names a C library or a compiler runtime declares for itself that
// the pinned toolchain's link does not contain (reject/reserved_own_link_*.c
// for those it does): functions named like compiler-rt's integer builtins
// (the pinned link uses libgcc, which has none of these three, and compiler-rt
// is not linked in any oracle build), a calendar helper, a struct tag and a
// field in the style of a C library's time code.
#include <stdint.h>

struct _CalDate {
  int32_t __year;
  int32_t __yday;
  int64_t __tm_gmtoff;
};

// The product, or 0 when it does not fit in 32 bits.
int32_t __mulosi4(int32_t a, int32_t b) {
  int64_t p = (int64_t)a * b;
  if (p > INT32_MAX || p < INT32_MIN) {
    return 0;
  }
  return (int32_t)p;
}

int32_t __popcountsi2(uint32_t a) {
  int32_t n = 0;
  while (a != 0) {
    n = n + (int32_t)(a & 1u);
    a = a >> 1;
  }
  return n;
}

int32_t __clzsi2(uint32_t a) {
  int32_t n = 0;
  uint32_t bit = 0x80000000u;
  while (bit != 0 && (a & bit) == 0) {
    n = n + 1;
    bit = bit >> 1;
  }
  return n;
}

static int64_t __year_to_secs(int64_t y) {
  return (y - 1970) * 31536000;
}

int64_t __date_secs(struct _CalDate d) {
  int64_t s = __year_to_secs(d.__year);
  return s + (int64_t)d.__yday * 86400 - d.__tm_gmtoff;
}

// lhl-case: __mulosi4 [6,7]
// lhl-case: __mulosi4 [65536,65536]
// lhl-case: __mulosi4 [-2147483648,-1]
// lhl-case: __mulosi4 [-46341,46341]
// lhl-case: __popcountsi2 [0]
// lhl-case: __popcountsi2 [4294967295]
// lhl-case: __popcountsi2 [2863311530]
// lhl-case: __clzsi2 [0]
// lhl-case: __clzsi2 [1]
// lhl-case: __clzsi2 [2147483648]
// lhl-case: __clzsi2 [65535]
// lhl-case: __date_secs [[2000,10,3600]]
// lhl-case: __date_secs [[-2147483648,0,0]]
