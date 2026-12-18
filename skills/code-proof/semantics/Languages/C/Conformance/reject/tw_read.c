// expect-reject: used outside a test-and-write guard
#include <stddef.h>
static int set(int a, int *p) {
  if (p) *p = a;
  return *p;
}
int f(int a) { int x = 0; return set(a, &x) + set(a, NULL); }
