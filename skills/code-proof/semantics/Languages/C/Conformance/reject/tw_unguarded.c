// expect-reject: used outside a test-and-write guard
#include <stddef.h>
static int set(int a, int *p) {
  if (p) *p = a;
  *p = 2;
  return 0;
}
int f(int a) { int x = 0; return set(a, &x) + x; }
