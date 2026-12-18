// expect-reject: stdckdint.h
// <stdckdint.h> is C23; the pin is -std=c17 and admits only its headers.
#include <stdckdint.h>
int f(int a) {
  int r;
  if (ckd_add(&r, a, 1)) return -1;
  return r;
}
