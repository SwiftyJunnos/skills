// expect-reject: compound assignment += to a non-int
#include <stdbool.h>
int f(bool b) {
  int r = (b += 1);
  return r;
}
