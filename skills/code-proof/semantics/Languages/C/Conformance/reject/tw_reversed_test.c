// expect-reject: null test of a pointer
#include <stddef.h>
static int set(int a, int *p) {
  if (!p) return a;
  *p = a;
  return 0;
}
int f(int a) { int x = 1; return set(a, &x) + set(a, NULL); }
