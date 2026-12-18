// expect-reject: the same object passed twice
// In place, reads in two blocks: the lockstep count is per block.
static void tb(const int *in, int *out, int n) { int x = *in++; while (n > 0) { *out++ = x; x = *in++; n--; } }
int f(int i) { int a[3] = {i, 2, 3}; tb(a, a, 2); return a[1]; }
