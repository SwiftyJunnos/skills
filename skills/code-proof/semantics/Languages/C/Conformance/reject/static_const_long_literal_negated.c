// expect-reject: integer literal of type long converted to int32_t
#include <stdint.h>
static const int32_t m = -2147483649;
int f(void) {
  return m;
}
