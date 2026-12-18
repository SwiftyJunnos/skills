// expect-reject: is used outside the guard
#include <stddef.h>
static int set(int *p, int *q) {
  int d;
  if (!p) p = &d;
  if (!q) q = &d;
  *p = 1;
  *q = 2;
  return 0;
}
int f(int a) { return set(NULL, NULL) + a; }
