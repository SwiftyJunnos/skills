// expect-reject: result of __builtin_add_overflow of type bool
#include <stdbool.h>
int f(int a) {
  bool b;
  if (__builtin_add_overflow(a, 1, &b)) return 1;
  return b;
}
