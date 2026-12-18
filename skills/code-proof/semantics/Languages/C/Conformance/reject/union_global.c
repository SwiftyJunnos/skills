// expect-reject: union global variable
#include <stdint.h>
union u { uint64_t q; uint32_t w[2]; };
union u g;
uint32_t f(uint64_t a) { g.q = a; return g.w[1]; }
