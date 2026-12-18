// expect-reject: typedef name wchar_t outside the slice
#include <stddef.h>
int f(int a) {
  wchar_t c = a;
  return c;
}
