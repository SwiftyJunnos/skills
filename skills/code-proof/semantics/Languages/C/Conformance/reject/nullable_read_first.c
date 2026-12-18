// expect-reject: may read *acc before writing it
#include <stddef.h>
static int add(int step, int *acc) {
  int d;
  if (!acc) acc = &d;
  *acc += step;
  return *acc;
}
int f(int a) { return add(a, NULL); }
