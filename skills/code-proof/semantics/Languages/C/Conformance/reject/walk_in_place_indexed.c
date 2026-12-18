// expect-reject: the same object passed twice
// In place, the input indexed and the output stepped.
static void ix(const int *in, int *out, int n) { for (int k = 0; k < n; k++) { int x = in[k]; *out++ = x; } }
int f(int i) { int a[2] = {i, 2}; ix(a, a, 2); return a[1]; }
