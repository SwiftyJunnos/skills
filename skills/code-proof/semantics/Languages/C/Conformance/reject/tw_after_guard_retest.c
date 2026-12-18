// expect-reject: used other than as *p, p->m or an argument
#include <stddef.h>
static int set(int a, int *p) {
  int d;
  if (!p) p = &d;
  *p = a;
  if (p) *p = a + 1;
  return 0;
}
int f(int a) { return set(a, NULL); }
