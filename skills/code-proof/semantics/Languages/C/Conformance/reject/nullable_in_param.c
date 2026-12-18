// expect-reject: assignment to or of a pointer
#include <stddef.h>
static int get(const int *p) {
  int d = 0;
  if (!p) p = &d;
  return *p;
}
int f(int a) { return get(NULL) + a; }
