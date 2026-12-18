// expect-reject: the same object passed twice
// The output one element ahead of the input in one array.
static void sh(const int *in, int *out, int n) { while (n > 0) { *out++ = *in++; n--; } }
int f(int i) { int a[3] = {i, 2, 3}; sh(a, &a[1], 2); return a[2]; }
