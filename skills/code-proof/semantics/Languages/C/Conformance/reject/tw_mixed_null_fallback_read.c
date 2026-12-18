// expect-reject: may read *p before writing it
#include <stddef.h>
static int set(int a, int *p) {
  if (a > 5) {
    if (p) *p = a;
    return 1;
  }
  int b, d;
  if (!p) p = &d;
  b = *p;
  *p = a;
  return b;
}
int f(int a) { return set(a, NULL); }
