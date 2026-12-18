// expect-reject: struct member of a union with a field of type struct
#include <stdint.h>
struct in { uint32_t v; };
struct out { struct in i; uint32_t w; };
union u { uint64_t q; struct out s; };
uint32_t f(uint64_t a) { union u x; x.q = a; return x.s.w; }
