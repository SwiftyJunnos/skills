// expect-reject: read of x, which may be uninitialised
// With &x the guarded write runs, but a path returning before it leaves
// the caller's unassigned x unwritten.
#include <stddef.h>
static void set(int a, int *p) {
  if (a > 0) return;
  if (p) *p = a; else a = 0;
}
int f(int a) { int x; set(a, &x); return x; }
