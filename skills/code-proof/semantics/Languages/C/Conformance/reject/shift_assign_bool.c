// expect-reject: compound assignment <<= to a non-int
#include <stdbool.h>
bool f(bool b) {
  b <<= 1;
  return b;
}
