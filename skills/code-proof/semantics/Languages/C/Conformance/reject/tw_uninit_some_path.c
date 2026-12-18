// expect-reject: read of x, which may be uninitialised
#include <stddef.h>
static int set(int a, int *p) {
  if (a > 0) {
    if (p) *p = a;
  }
  return 0;
}
int f(int a) { int x; set(a, &x); return x; }
