// expect-reject: integer literal of type unsigned int converted to int16_t
// The literal's value does not fit in 16 bits: the conversion changes it
// (clang warns, -Wconstant-conversion).
#include <stdint.h>
int16_t f(void) {
  int16_t s = 0x18000u;
  return s;
}
