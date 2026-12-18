// expect-reject: unsequenced calls
#include <stdlib.h>
int g(int x) {
  if (x < 0) abort();
  return x;
}
int f(int a) {
  return g(a) + g(-a);
}
