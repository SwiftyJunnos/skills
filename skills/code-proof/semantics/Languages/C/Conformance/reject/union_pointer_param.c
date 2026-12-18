// expect-reject: pointer to a union
#include <stdint.h>
union u { uint64_t q; uint32_t w[2]; };
void set(union u *p) { p->q = 1; }
uint32_t f(void) { union u x; set(&x); return x.w[0]; }
