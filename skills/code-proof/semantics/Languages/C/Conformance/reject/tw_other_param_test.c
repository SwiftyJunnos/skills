// expect-reject: its body must be exactly *q = e;
#include <stddef.h>
static int set(int a, int *p, int *q) {
  if (q) *p = a;
  if (p) *p = a;
  if (q) *q = a;
  return 0;
}
int f(int a) { int x = 1; int y = 2; return set(a, &x, &y) + set(a, &x, NULL) + x + y; }
