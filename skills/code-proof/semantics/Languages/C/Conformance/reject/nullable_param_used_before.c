// expect-reject: the parameter is used before the guard
#include <stddef.h>
static int set(int a, int *p) {
  if (a) *p = 2;
  int d;
  if (!p) p = &d;
  *p = 1;
  return 0;
}
int f(int a) { return set(a, NULL); }
