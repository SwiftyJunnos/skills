// expect-reject: the same object passed twice
// The written array read beside the call.
static int fill(int *p, int n) { for (int i = 0; i < n; i++) p[i] = i; return n; }
int f(int i) { int a[2] = {i, i}; return fill(a, 2) + a[0]; }
