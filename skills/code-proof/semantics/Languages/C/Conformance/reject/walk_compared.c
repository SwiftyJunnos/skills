// expect-reject: null test of a pointer
// Two walked pointers compared.
static int same(const int *p, const int *q) { return p[0] + (p == q); }
int f(int i) { int a[2] = {i, i}; return same(a, &a[1]); }
