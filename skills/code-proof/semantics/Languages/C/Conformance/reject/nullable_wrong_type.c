// expect-reject: does not compile
#include <stddef.h>
static int set(int *p) {
  long d;
  if (!p) p = &d;
  *p = 1;
  return 0;
}
int f(int a) { return set(NULL) + a; }
