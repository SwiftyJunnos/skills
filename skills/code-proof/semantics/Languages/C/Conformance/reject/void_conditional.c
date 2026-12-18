// expect-reject: expression statement without effect or outside the slice
#include <stdlib.h>
int f(int a) {
  a ? abort() : abort();
  return a;
}
