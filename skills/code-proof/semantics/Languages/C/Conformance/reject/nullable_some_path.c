// expect-reject: may read *res before writing it
#include <stddef.h>
static int get(int a, int *res) {
  int d;
  if (!res) res = &d;
  if (a > 0) *res = a;
  return 1;
}
int f(int a) { return get(a, NULL); }
