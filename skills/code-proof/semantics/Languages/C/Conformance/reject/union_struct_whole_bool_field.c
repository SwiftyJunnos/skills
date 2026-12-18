// expect-reject: struct member of a union with a field of type bool
#include <stdint.h>
#include <stdbool.h>
struct fl { uint32_t v; bool neg; };
union u { uint64_t q; struct fl s; };
uint32_t f(uint64_t a) { union u x; x.q = a; struct fl y = x.s; return y.v; }
