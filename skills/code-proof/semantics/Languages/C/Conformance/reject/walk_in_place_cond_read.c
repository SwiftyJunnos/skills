// expect-reject: the same object passed twice
// In place, a read that may be skipped: the input may fall behind.
static void cr(const int *in, int *out, int n, int c) { while (n > 0) { int x = 0; if (c) x = *in++; *out++ = x; n--; } }
int f(int i) { int a[2] = {i, 2}; cr(a, a, 2, 0); return a[0]; }
