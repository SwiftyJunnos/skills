// expect-reject: pointer arithmetic
// A walked pointer cast away from const and indexed through the alias.
static void bump(const int *p) { int *q = (int *)p; q[0] += 1; }
int f(int i) { int a[1] = {i}; bump(a); return a[0]; }
