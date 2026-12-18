// expect-reject: assignment to or of a pointer
#include <stddef.h>
static int set(int *p) {
  int d;
  if (!p) p = &d; else *p = 0;
  *p = 1;
  return 0;
}
int f(int a) { return set(NULL) + a; }
