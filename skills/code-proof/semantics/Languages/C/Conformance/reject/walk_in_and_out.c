// expect-reject: the same object passed twice
// One array as the source and destination of a copy.
static void cp(const int *s, int *d, int n) { for (int i = 0; i < n; i++) d[i] = s[i]; }
int f(int i) { int a[2] = {i, 2}; cp(a, a, 2); return a[0]; }
