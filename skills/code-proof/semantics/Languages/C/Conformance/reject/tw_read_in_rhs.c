// expect-reject: with p in e (a read of *p)
#include <stddef.h>
static int add(int a, int *p) {
  if (p) *p = *p + a;
  return a;
}
int f(int a) { int x = 1; return add(a, &x) + add(a, NULL); }
