// expect-reject: unsequenced call and operation that may fail
// *p++ beside a call that may abort: which runs first is unspecified, and
// the step may be undefined.
#include <stdlib.h>
static int chk(int v) { if (v < 0) abort(); return v; }
static int sc(const int *p, int v) { int s = *p++ + chk(v); return s; }
int f(int i) { int a[1] = {i}; return sc(&a[1], i); }
