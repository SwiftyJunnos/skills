// expect-reject: used outside a test-and-write guard
#include <stddef.h>
static int set(int a, int *p) { *p = a; return 0; }
static int maybe(int a, int *p) {
  if (p) *p = a;
  return set(a, p);
}
int f(int a) { int x = 1; return maybe(a, &x) + maybe(a, NULL); }
