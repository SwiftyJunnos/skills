// expect-reject: its fallback must be a local declared before it
#include <stddef.h>
static int d;
static int set(int a, int *p) {
  if (!p) p = &d;
  *p = a;
  return 0;
}
int f(int a) { return set(a, NULL); }
