// expect-reject: integer literal of type long converted to int32_t
// A literal of a wider signed type stays rejected in an assignment: clang
// warns that the value changes (-Wconstant-conversion).
#include <stdint.h>
static void set(int32_t *q) { *q = 2147483648; }
int32_t f(void) {
  int32_t x = 0;
  set(&x);
  return x;
}
