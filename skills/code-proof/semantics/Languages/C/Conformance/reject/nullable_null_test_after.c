// expect-reject: used other than as *p, p->m or an argument
#include <stddef.h>
static int set(int *p) {
  int d;
  if (!p) p = &d;
  if (p) *p = 1;
  return 0;
}
int f(int a) { return set(NULL) + a; }
