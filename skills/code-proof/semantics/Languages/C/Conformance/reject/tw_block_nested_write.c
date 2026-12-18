// expect-reject: used in its body other than as *p = e;
#include <stddef.h>
static int set(int a, int *p) {
  if (p) { *p = a; if (a > 0) *p = a + 1; }
  return a;
}
int f(int a) { int x = 1; return set(a, &x) + set(a, NULL) + x; }
