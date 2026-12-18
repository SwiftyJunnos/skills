// expect-reject: null pointer constant other than 0 or NULL
#include <stddef.h>
static int set(int a, int *p) {
  if (p) *p = a;
  return 0;
}
int f(int a) { return set(a, (int *)(1 - 1)); }
