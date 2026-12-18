// expect-reject: its body must be exactly *p = e; or a block with exactly one
// Reversed: the guarded branch (the else) passes p on instead of writing
// *p = e;.
#include <stddef.h>
static void put(int *q) { *q = 0; }
static int set(int a, int *p) {
  if (p == NULL) a = 1; else { put(p); a = 2; }
  return a;
}
int f(int a) { int x = 1; return set(a, &x) + x; }
