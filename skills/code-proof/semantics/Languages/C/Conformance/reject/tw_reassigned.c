// expect-reject: used outside a test-and-write guard
#include <stddef.h>
static int set(int a, int *p, int *q) {
  p = q;
  if (p) *p = a;
  return 0;
}
int f(int a) { int x = 1; int y = 2; return set(a, &x, &y) + x + y; }
