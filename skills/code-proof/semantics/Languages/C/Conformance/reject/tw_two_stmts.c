// expect-reject: its body must be exactly *p = e;
#include <stddef.h>
static int set(int a, int *p) {
  if (p) { *p = a; *p = a + 1; }
  return a;
}
int f(int a) { int x = 1; return set(a, &x) + set(a, NULL); }
