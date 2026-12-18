// expect-reject: used other than as *p, p->m or an argument
#include <stddef.h>
static int set(int a, int *p) {
  if (p && a > 0) *p = a;
  return 0;
}
int f(int a) { int x = 1; return set(a, &x) + set(a, NULL); }
