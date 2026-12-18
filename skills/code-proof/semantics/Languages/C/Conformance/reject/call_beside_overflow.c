// expect-reject: unsequenced call and operation that may fail
#include <stdlib.h>
int g(int x) {
  if (x < 0) abort();
  return x;
}
int f(int a) {
  return g(a) + (a + 1);
}
