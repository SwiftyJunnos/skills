// expect-reject: assignment to or of a pointer
#include <stddef.h>
static int set(int a, int *p) {
  int d;
  if (a) {
    if (!p) p = &d;
  }
  *p = 1;
  return 0;
}
int f(int a) { return set(a, NULL); }
