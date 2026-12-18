// expect-reject: union as a struct member
#include <stdint.h>
union u { uint64_t q; uint32_t w[2]; };
struct s { union u v; int tag; };
int f(int a) { return a; }
