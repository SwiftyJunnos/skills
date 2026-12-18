// expect-reject: an else naming p
// The else branch (p null) reads *p.
#include <stddef.h>
static int set(int a, int *p) {
  if (p) *p = a; else a = *p;
  return a;
}
int f(int a) { int x = 1; return set(a, &x) + x; }
