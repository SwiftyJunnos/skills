// expect-reject: array of unions
#include <stdint.h>
union u { uint64_t q; uint32_t w[2]; };
uint32_t f(uint64_t a) { union u x[2]; x[0].q = a; return x[0].w[1]; }
