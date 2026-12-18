// expect-reject: the same object passed twice
// In place, the write before the read: the read would see the write.
static void f2(const int *in, int *out, int n) { while (n > 0) { *out++ = 0; int x = *in++; (void)x; n--; } }
int f(int i) { int a[2] = {i, 2}; f2(a, a, 2); return a[0]; }
