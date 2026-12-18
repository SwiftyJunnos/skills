// expect-reject: is used outside the guard
#include <stddef.h>
static int set(int *p) {
  int d = 0;
  if (!p) p = &d;
  *p = 1;
  return d;
}
int f(int a) { return set(NULL) + a; }
