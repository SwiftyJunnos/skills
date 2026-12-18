// expect-reject: anonymous struct or union outside an access to a union member
#include <stdint.h>
int f(uint32_t a) {
  union { uint32_t w; struct { uint16_t lo, hi; } s; } u;
  u.w = a;
  return (int)sizeof(u.s);
}
