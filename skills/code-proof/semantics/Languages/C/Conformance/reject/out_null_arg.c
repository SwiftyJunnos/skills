// expect-reject: null pointer argument
#include <stddef.h>
void set(int *p) { *p = 1; }
int f(int a) {
  set(NULL);
  return a;
}
