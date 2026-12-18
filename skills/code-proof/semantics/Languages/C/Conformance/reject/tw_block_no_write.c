// expect-reject: its body must be exactly *p = e; or a block with exactly one *p = e;
#include <stddef.h>
static int set(int a, int *p) {
  int t = 0;
  if (p) { t = a; }
  return a + t;
}
int f(int a) { int x = 1; return set(a, &x) + set(a, NULL) + x; }
