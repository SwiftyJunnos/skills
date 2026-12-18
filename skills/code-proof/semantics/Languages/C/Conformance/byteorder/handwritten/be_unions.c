// Unions read through another member than the one last written, on a big-endian
// target (--byte-order big): the double-word shape of CMSIS-NN's arm_nn_long_long
// and of soft-arithmetic libraries, members of different sizes, array members
// indexed, a struct member of two halves. Every read reads written bytes only.
#include <stdint.h>

struct dbl { uint32_t low; int32_t high; };
union ll { int64_t all; struct dbl w; };
union word { uint32_t w; int32_t i; uint16_t h[2]; uint8_t b[4]; int8_t sb[4]; };
struct pair16 { uint16_t a; uint16_t b; };
union pw { struct pair16 p; uint32_t w; };

static int64_t join(uint32_t lo, int32_t hi) {
  union ll u;
  u.w.low = lo;
  u.w.high = hi;
  return u.all;
}

static int64_t low_of(int64_t x) {
  union ll u;
  u.all = x;
  return u.w.low;
}

static int64_t high_of(int64_t x) {
  union ll u;
  u.all = x;
  return u.w.high;
}

static int32_t byte_of(uint32_t x, int32_t k) {
  union word u;
  u.w = x;
  return u.b[k];
}

static int32_t sbyte_of(uint32_t x, int32_t k) {
  union word u;
  u.w = x;
  return u.sb[k];
}

static int32_t half_of(uint32_t x, int32_t k) {
  union word u;
  u.w = x;
  return u.h[k];
}

static int64_t from_bytes(int32_t b0, int32_t b1, int32_t b2, int32_t b3) {
  union word u;
  u.b[0] = (uint8_t)b0;
  u.b[1] = (uint8_t)b1;
  u.b[2] = (uint8_t)b2;
  u.b[3] = (uint8_t)b3;
  return u.i;
}

static int64_t pair_word(int32_t a, int32_t b) {
  union pw u;
  u.p.a = (uint16_t)a;
  u.p.b = (uint16_t)b;
  return u.w;
}

// CMSIS-NN's arm_nn_doubling_high_mult_no_sat (C branch), verbatim shape.
static int32_t no_sat(int32_t m1, int32_t m2) {
  int32_t result = 0;
  union ll mult;
  mult.w.low = 1 << 30;
  mult.w.high = 0;
  mult.all = mult.all + (int64_t)m1 * m2;
  result = (int32_t)(mult.all >> 31);
  return result;
}

// lhl-case: join [1,2]
// lhl-case: join [4294967295,-1]
// lhl-case: join [0,-2147483648]
// lhl-case: join [305419896,-1698898192]
// lhl-case: low_of [1]
// lhl-case: low_of [81985529216486895]
// lhl-case: high_of [81985529216486895]
// lhl-case: high_of [-2]
// lhl-case: byte_of [305419896,0]
// lhl-case: byte_of [305419896,3]
// lhl-case: sbyte_of [4041261184,0]
// lhl-case: sbyte_of [4041261184,3]
// lhl-case: half_of [305419896,0]
// lhl-case: half_of [305419896,1]
// lhl-case: from_bytes [1,2,3,4]
// lhl-case: from_bytes [255,0,0,128]
// lhl-case: pair_word [4660,22136]
// lhl-case: no_sat [1073741824,1073741824]
// lhl-case: no_sat [100,1073741824]
// lhl-case: no_sat [-1000,1073741824]
// lhl-case: no_sat [2147483647,2147483647]
// lhl-case: no_sat [-2147483648,2147483647]
// lhl-case: no_sat [0,0]
