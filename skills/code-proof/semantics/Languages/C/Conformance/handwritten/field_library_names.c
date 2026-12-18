// Struct and union fields named like C library functions (C17 6.2.3: each
// struct or union has its own name space for its members, so only
// file-scope identifiers can clash with the library's): `exp`, `log`,
// `abs`, `sqrt`, `pow`, `div`. The type-generic macros of <tgmath.h> spell
// some of them, but neither the program nor the oracle harness includes
// that header. A software floating-point unpacked record uses such names.
#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>

struct unpacked { bool sign; int32_t exp; uint64_t sig; };
struct stats { int32_t log; int32_t abs; uint32_t sqrt; int64_t pow; int32_t div; };
union bits { uint32_t exp; uint16_t log[2]; };

static struct unpacked unpack(uint32_t a) {
  struct unpacked u;
  u.sign = a >> 31;
  u.exp = (int32_t)((a >> 23) & 0xff) - 127;
  u.sig = a & 0x7fffffu;
  return u;
}

int64_t f32_exp(uint32_t a) {
  struct unpacked u = unpack(a);
  return u.sign ? -(int64_t)u.exp : u.exp;
}

int64_t stats_sum(int32_t x) {
  struct stats s = { x, x < 0 ? -x : x, (uint32_t)x * 2u, (int64_t)x * x, x / 3 };
  s.log += 1;
  return s.log + s.abs + s.sqrt + s.pow + s.div;
}

uint32_t union_fields(uint32_t x) {
  union bits b;
  b.exp = x;
  return b.log[1];
}

// A local and a parameter named like library functions (block scope).
int32_t locals(int32_t exp) {
  int32_t log = exp * 2;
  return log + exp;
}

// lhl-case: f32_exp [1065353216]
// lhl-case: f32_exp [3212836864]
// lhl-case: f32_exp [0]
// lhl-case: f32_exp [2139095040]
// lhl-case: stats_sum [7]
// lhl-case: stats_sum [-9]
// lhl-case: stats_sum [-2147483648]
// lhl-case: union_fields [305419896]
// lhl-case: locals [5]
// lhl-case: locals [1073741824]
