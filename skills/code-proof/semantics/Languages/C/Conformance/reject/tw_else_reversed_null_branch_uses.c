// expect-reject: null test of a pointer
// Reversed with p written under !p (a null dereference): not the shape.
#include <stddef.h>
static int set(int a, int *p) {
  if (!p) *p = a; else a = 0;
  return a;
}
int f(int a) { int x = 1; return set(a, &x) + x; }
