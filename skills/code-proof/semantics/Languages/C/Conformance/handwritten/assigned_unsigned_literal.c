// A literal of an unsigned type (C17 6.4.4.1p5: a hex or octal literal past
// the signed range, or one with a `u` suffix) as the whole initializer or
// assigned value of an object of a signed type: the conversion is
// implementation-defined (6.3.1.3p3) and the pinned clang wraps it modulo
// 2^N. Saturating fixed-point code stores such constants through an
// out-parameter (`*q = 0x80000000;`) and into locals.
#include <stdint.h>
#include <stdbool.h>

struct pair { int32_t lo; int16_t s; };

// The saturated absolute value of a Q31 sample: the minimum maps to the
// maximum, written through an out-parameter.
static void abs_sat(const int32_t *in, int32_t *out) {
  if (*in > 0) {
    *out = *in;
  } else if (*in == (int32_t)0x80000000) {
    *out = 0x7FFFFFFF;
  } else {
    *out = -*in;
  }
}

static int32_t clip(int32_t *q, int64_t v) {
  if (v > 0x7FFFFFFF) {
    *q = 0x7FFFFFFFu;
    return 1;
  }
  if (v < -0x7FFFFFFF - 1) {
    *q = 0x80000000;
    return -1;
  }
  *q = (int32_t)v;
  return 0;
}

int32_t abs_q31(int32_t x) {
  int32_t r = 0;
  abs_sat(&x, &r);
  return r;
}

int32_t clip_val(int64_t v) {
  int32_t q = 0;
  int32_t s = clip(&q, v);
  return q - s;
}

int32_t local_min(void) {
  int32_t m = 0x80000000;
  return m;
}

int32_t assigned_all_ones(int32_t x) {
  int32_t m = x;
  m = 0xFFFFFFFF;
  return m;
}

int16_t short_min(void) {
  int16_t s = 0x8000u;
  return s;
}

int8_t byte_neg(int8_t b) {
  b = 0x80u;
  return b;
}

int64_t long_min(void) {
  int64_t w;
  w = 0x8000000000000000;
  return w;
}

long ulong_max_to_long(void) {
  long w = 18446744073709551615u;
  return w;
}

int octal_all_ones(void) {
  int x = 037777777777;
  return x;
}

// The conversion applies to the literal's value: -0x1u is UINT_MAX.
int32_t negated(void) {
  int32_t x = -0x1u;
  return x;
}

struct pair fields(void) {
  struct pair p = { 0x80000000, 0x8000u };
  if (p.lo != (int32_t)0x80000000 || p.s != -32768) return p;
  p.lo = 0xC0000000;
  p.s = 0xFFFE;
  return p;
}

int32_t elem(int i) {
  int32_t a[3] = { 0, 0, 0 };
  a[1] = 0x80000001;
  return a[i];
}

// Formerly rejection programs, superseded.
int hex_literal_big(void) {
  int x = 0x80000000;
  return x;
}

int literal_suffix(void) {
  int x = 1u;
  return x;
}

long literal_ulong_to_long(void) {
  long x = 9223372036854775808u;
  return x;
}

// INT32_MIN - 1 overflows: the wrapped value is really negative.
int32_t below_min(int32_t d) {
  int32_t m = 0x80000000;
  return m - d;
}

// lhl-case: abs_q31 [5]
// lhl-case: abs_q31 [-5]
// lhl-case: abs_q31 [0]
// lhl-case: abs_q31 [-2147483648]
// lhl-case: abs_q31 [2147483647]
// lhl-case: clip_val [3000000000]
// lhl-case: clip_val [-3000000000]
// lhl-case: clip_val [-2147483648]
// lhl-case: clip_val [17]
// lhl-case: local_min []
// lhl-case: assigned_all_ones [7]
// lhl-case: short_min []
// lhl-case: byte_neg [3]
// lhl-case: long_min []
// lhl-case: ulong_max_to_long []
// lhl-case: octal_all_ones []
// lhl-case: negated []
// lhl-case: fields []
// lhl-case: elem [1]
// lhl-case: elem [3]
// lhl-case: hex_literal_big []
// lhl-case: literal_suffix []
// lhl-case: literal_ulong_to_long []
// lhl-case: below_min [0]
// lhl-case: below_min [1]
// lhl-case: below_min [-1]
