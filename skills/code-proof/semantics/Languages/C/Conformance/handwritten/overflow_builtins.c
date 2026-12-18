// The checked-arithmetic builtins `__builtin_add_overflow(a, b, &r)`,
// `__builtin_sub_overflow`, `__builtin_mul_overflow` (clang's documentation):
// `a op b` on the mathematical integers, stored in `r` wrapped to r's type,
// and the result whether the exact value does not fit. Never undefined. The
// operands' types and r's may all differ. Calendar code adds a year offset
// with a check, and saturating code multiplies with one.
#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>

struct span { int64_t secs; int32_t days; };

enum { BASE = 1900 };

// A checked year: -1 on overflow.
int32_t year_of(int32_t off) {
  int32_t y;
  if (__builtin_add_overflow(off, BASE, &y)) return -1;
  return y;
}

// The flag and the wrapped value together.
int64_t add_flag(int32_t a, int32_t b) {
  int32_t r;
  bool o = __builtin_add_overflow(a, b, &r);
  return (int64_t)r * 2 + o;
}

int64_t sub_flag(int64_t a, int64_t b) {
  int64_t r = 0;
  int o = __builtin_sub_overflow(a, b, &r);
  return o ? -1 : r;
}

// Mixed types: unsigned operands, a signed narrow result, and back.
int32_t mixed(uint32_t a, int32_t b) {
  int16_t r;
  bool o = __builtin_mul_overflow(a, b, &r);
  return r * 2 + o;
}

uint32_t to_unsigned(int32_t a, int32_t b) {
  uint8_t r;
  if (__builtin_sub_overflow(a, b, &r)) return 1000u + r;
  return r;
}

// A field result, a 64-bit product of 32-bit operands that never overflows.
struct span days_to_span(int32_t days) {
  struct span s = { 0, days };
  if (__builtin_mul_overflow(days, 86400, &s.secs)) abort();
  return s;
}

// Through an out-parameter of a helper, and the result as an operand.
static bool scale(int32_t x, int32_t k, int32_t *out) {
  return __builtin_mul_overflow(x, k, out);
}

int32_t saturate(int32_t x, int32_t k) {
  int32_t r;
  if (scale(x, k, &r)) return (x < 0) != (k < 0) ? INT32_MIN : INT32_MAX;
  return r;
}

// The result is the operand's own object: the arguments are read first.
int32_t self_add(int32_t r, int32_t d) {
  int32_t t = r;
  int o = __builtin_add_overflow(t, d, &t);
  return o * 7 + t;
}

// 128-bit and unsigned 64-bit results.
int64_t wide(int64_t a, int64_t b) {
  __int128 r;
  bool o = __builtin_mul_overflow(a, b, &r);
  return o ? -1 : (int64_t)(r >> 64);
}

int64_t umul64(uint64_t a, uint64_t b) {
  uint64_t r;
  if (__builtin_mul_overflow(a, b, &r)) return -1;
  return (int64_t)(r >> 1);
}

// The wrapped result used in arithmetic that overflows: ub.
int32_t twice(int32_t a, int32_t b) {
  int32_t r;
  (void)__builtin_add_overflow(a, b, &r);
  return r * 2;
}

// Arithmetic beside the builtin: the operands are undefined when they
// overflow, not the builtin.
int32_t outer(int32_t a, int32_t b) {
  int32_t r;
  int32_t o = __builtin_add_overflow(a, b, &r);
  return r + o;
}

// lhl-case: twice [1073741824,0]
// lhl-case: twice [2147483647,1]
// lhl-case: year_of [126]
// lhl-case: year_of [2147483647]
// lhl-case: year_of [-2147483648]
// lhl-case: add_flag [2147483647,1]
// lhl-case: add_flag [-2147483648,-1]
// lhl-case: add_flag [5,-9]
// lhl-case: sub_flag [-9223372036854775808,1]
// lhl-case: sub_flag [9223372036854775807,-1]
// lhl-case: sub_flag [100,1]
// lhl-case: mixed [3,-4]
// lhl-case: mixed [4294967295,1]
// lhl-case: mixed [16384,2]
// lhl-case: mixed [0,-2147483648]
// lhl-case: to_unsigned [10,3]
// lhl-case: to_unsigned [3,10]
// lhl-case: to_unsigned [300,0]
// lhl-case: days_to_span [24855]
// lhl-case: days_to_span [-2147483648]
// lhl-case: saturate [65536,32768]
// lhl-case: saturate [-65536,32768]
// lhl-case: saturate [1000,-1000]
// lhl-case: self_add [2147483647,1]
// lhl-case: self_add [-3,4]
// lhl-case: wide [9223372036854775807,9223372036854775807]
// lhl-case: wide [-9223372036854775808,2]
// lhl-case: wide [-9223372036854775808,-9223372036854775808]
// lhl-case: umul64 [4294967296,4294967296]
// lhl-case: umul64 [4294967295,4294967297]
// lhl-case: outer [2147483647,1]
// lhl-case: outer [2147483646,0]
// lhl-case: outer [2147483647,0]
