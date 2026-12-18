// expect-reject: struct member of a union with a field of type array
#include <stdint.h>
struct ar { uint32_t v[2]; };
union u { uint64_t q; struct ar s; };
uint32_t f(uint64_t a) { union u x; x.q = a; struct ar y = x.s; return y.v[1]; }
