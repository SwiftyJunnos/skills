// expect-reject: its body must be exactly *p = e; or a block with exactly one
// Reversed, with two writes in the guarded branch.
#include <stddef.h>
static int set(int a, int *p) {
  if (!p) a = 0; else { *p = a; *p = a + 1; }
  return a;
}
int f(int a) { int x = 1; return set(a, &x) + x; }
