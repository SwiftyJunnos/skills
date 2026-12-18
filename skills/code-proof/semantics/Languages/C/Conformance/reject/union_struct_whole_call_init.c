// expect-reject: call in the struct value initialising a union
#include <stdint.h>
struct pr { uint32_t a; uint32_t b; };
union u { struct pr p; uint64_t q; };
static struct pr mk(uint32_t a) { struct pr r = { a, a }; return r; }
uint64_t f(uint32_t a) { union u x = { mk(a) }; return x.q; }
