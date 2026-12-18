// Const-qualified parameters passed by value (C17 6.7.3, 6.5.2.2p7): `const
// T x` is `T x`; the parameter object is const, so every write to it is a
// compile error (reject/const_value_param_*.c), and the argument is
// converted to the unqualified type as for `T x`.
#include <stdint.h>

struct P { int a; int b; };

static int32_t lin(const struct P p, const int8_t k) { return p.a * k + p.b; }

// A narrowing conversion of the argument (300 to int8_t is 44), a struct,
// _Bool, and signed overflow in the callee (ub).
int64_t mix(const uint32_t v, const long y, const _Bool z) {
  struct P p = {(int)v, 3};
  return lin(p, (int8_t)y) + z;
}

// Through a typedef name, and a conversion at the call (65535 + 1 wraps).
typedef unsigned short u16;
static int32_t hi(const u16 h) { return h >> 8; }
int32_t top(const int32_t x) { int32_t h = hi((u16)(x + 1)); return h + x / 2; }

// Formerly a rejection program.
int f(const int a) {
  return a;
}

// lhl-case: mix [1,2,true]
// lhl-case: mix [7,300,false]
// lhl-case: mix [2147483647,2,false]
// lhl-case: mix [4294967295,-1,true]
// lhl-case: top [65535]
// lhl-case: top [-1]
// lhl-case: top [256]
// lhl-case: top [2147483647]
// lhl-case: f [-5]
// lhl-case: f [2147483647]
