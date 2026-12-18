// expect-reject: used in its body other than as *p = e;
#include <stddef.h>
static int put(int a, int *p) { *p = a; return 0; }
static int set(int a, int *p) {
  if (p) { *p = a; put(a, p); }
  return a;
}
int f(int a) { int x = 1; return set(a, &x) + set(a, NULL) + x; }
