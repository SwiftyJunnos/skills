// expect-reject: typedef name max_align_t outside the slice
#include <stddef.h>
int f(int a) {
  return a + (int)sizeof(max_align_t);
}
