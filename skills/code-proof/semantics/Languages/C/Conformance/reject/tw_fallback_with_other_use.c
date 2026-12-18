// expect-reject: is used outside the guard
#include <stddef.h>
static int set(int a, int *p) {
  int b, d = 0;
  if (!p) p = &d;
  *p = a;
  b = d;
  return b;
}
int f(int a) { return set(a, NULL); }
