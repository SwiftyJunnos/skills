// expect-reject: used as a whole
#include <stdint.h>
union u { uint64_t q; struct { uint32_t lo, hi; } s; };
uint32_t f(uint64_t a) { union u x, y; x.q = a; y.s = x.s; return y.s.hi; }
