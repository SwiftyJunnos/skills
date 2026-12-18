// expect-reject: anonymous struct or union outside an access to a union member
#include <stdint.h>
uint32_t f(uint32_t x) {
  union { uint32_t w; uint16_t h[2]; } u;
  u.w = x;
  return sizeof(union { uint32_t w; });
}
