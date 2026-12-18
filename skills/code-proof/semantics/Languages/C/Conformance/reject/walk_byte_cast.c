// expect-reject: used other than as *p, p->m or an argument
// An int buffer read as bytes through a cast.
#include <stdint.h>
static int byte0(const uint32_t *w) { return ((const uint8_t *)w)[0]; }
int f(uint32_t x) { uint32_t a[1] = {x}; return byte0(a); }
