// expect-reject: the same object passed twice
// In place, *++out writes one element ahead of the read.
static void pr(const int *in, int *out, int n) { while (n > 0) { int x = *in++; *++out = x; n--; } }
int f(int i) { int a[3] = {i, 2, 3}; pr(a, a, 2); return a[2]; }
