// expect-reject: its body must be exactly *p = e;
#include <stddef.h>
static int add(int a, int *p) {
  if (p) *p += a;
  return a;
}
int f(int a) { int x = 1; return add(a, &x) + add(a, NULL); }
