// expect-reject: may read *p before writing it
#include <stddef.h>
static int set(int a, int *p) {
  if (p) *p = a;
  int d;
  if (!p) p = &d;
  return *p;
}
int f(int a) { return set(a, NULL); }
