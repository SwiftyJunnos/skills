// expect-reject: pointer type int * (variable q)
// The value of p++ used: a pointer local.
static void sv(int *p) { int *q = p++; (void)q; }
int f(int i) { int a[2] = {i, 2}; sv(a); return a[0]; }
