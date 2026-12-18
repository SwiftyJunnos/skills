// Block-scope anonymous unions (`union { ... } u;` inside a function, C17
// 6.7.2.3p6): the union type defined with its variables. Several variables
// of one declaration (copied into each other), an initializer, a shadowing
// declaration in an inner block, a declaration in a loop body (fresh each
// iteration), a struct member, a union defined through a macro, and an
// index outside an array member (ub). A read of bytes never written is `ub`
// in the model, stricter than C (DIVERGENCES.md 10): `half_only` reads only
// the written half.
#include <stdint.h>
#include <stdbool.h>

#define WORD union { uint32_t w; uint16_t h[2]; uint8_t b[4]; }

uint32_t swap_halves(uint32_t x) {
  union { uint32_t ui; uint16_t h[2]; } uA, uB;
  uA.ui = x;
  uB.h[0] = uA.h[1];
  uB.h[1] = uA.h[0];
  return uB.ui;
}

uint32_t shadow(uint32_t x) {
  union { uint32_t ui; uint16_t h[2]; } u;
  u.ui = x;
  uint32_t r = u.h[1];
  {
    union { uint32_t ui; uint8_t b[4]; } u = { 0x01020304u }, v;
    v = u;
    r = r * 1000u + v.b[0];
  }
  return r + u.h[0];
}

uint32_t byte_sum(uint32_t x, int32_t n) {
  uint32_t s = 0;
  for (int32_t i = 0; i < n; i++) {
    WORD t;
    t.w = x + (uint32_t)i;
    s += t.b[0] + t.b[3];
  }
  return s;
}

int64_t parts(int64_t q) {
  union { int64_t all; struct { uint32_t lo; int32_t hi; } s; } r;
  r.all = q;
  r.s.hi += 1;
  return r.all;
}

uint32_t half_only(uint32_t x, bool whole) {
  union { uint32_t w; uint16_t h[2]; } u;
  u.h[0] = (uint16_t)x;
  return whole ? u.w : u.h[0];
}

uint32_t index_out(uint32_t x, int32_t i) {
  WORD u;
  u.w = x;
  return u.h[i];
}

// lhl-case: swap_halves [305419896]
// lhl-case: swap_halves [0]
// lhl-case: swap_halves [4294901760]
// lhl-case: shadow [305419896]
// lhl-case: shadow [4294967295]
// lhl-case: byte_sum [16909060, 0]
// lhl-case: byte_sum [16909060, 3]
// lhl-case: byte_sum [4294967295, 2]
// lhl-case: parts [0]
// lhl-case: parts [-1]
// lhl-case: parts [9223372036854775807]
// lhl-case: parts [9223372032559808512]
// lhl-case: half_only [65537, false]
// lhl-case: index_out [305419896, 1]
// lhl-case: index_out [305419896, 2]
