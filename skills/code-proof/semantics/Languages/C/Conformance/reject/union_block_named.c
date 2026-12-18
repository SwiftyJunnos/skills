// expect-reject: declaration in a block of union w
#include <stdint.h>
uint32_t f(uint32_t x) {
  union w { uint32_t ui; uint16_t h[2]; } u;
  u.ui = x;
  return u.h[0];
}
