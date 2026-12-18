// Plain char (signed per the pin) as a union member and as a mutable
// global, like signed char. Formerly two rejection programs (plain char was
// outside the slice), now the functions `f` and `g` below.
#include <stdint.h>

union u { unsigned w; char c[4]; };
unsigned f(unsigned a) { union u x; x.w = a; return x.w; }

char last;
int g(void) { last = 1; return last; }

int32_t byte_of(uint32_t a, int32_t i) {
  union u x;
  x.w = a;
  return x.c[i];
}

uint32_t set_byte(uint32_t a, int32_t i, int32_t v) {
  union u x;
  x.w = a;
  x.c[i] = (char)v;
  return x.w;
}

char seen;
int32_t remember(int32_t a) {
  int32_t before = seen;
  seen = (char)a;
  return before * 1000 + seen;
}

// lhl-case: f [3]
// lhl-case: g []
// lhl-case: byte_of [4294967295,0]
// lhl-case: byte_of [128,0]
// lhl-case: byte_of [16909060,3]
// lhl-case: byte_of [1,4]
// lhl-case: set_byte [0,1,200]
// lhl-case: set_byte [0,3,-1]
// lhl-case: remember [200]
// lhl-case: remember [-129]
