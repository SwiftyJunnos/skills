// expect-reject: bit-field
#include <stdint.h>
struct s { uint32_t a : 4; uint32_t b : 28; };
static int32_t f(int32_t x) { struct s v; v.a = (uint32_t)x; v.b = 0; return (int32_t)v.a; }
