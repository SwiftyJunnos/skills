// expect-reject: the same object passed twice
// In place, two writes per read: the output overtakes the input.
static void dup(const int *in, int *out, int n) { while (n > 0) { int x = *in++; *out++ = x; *out++ = x; n--; } }
int f(int i) { int a[4] = {i, 2, 3, 4}; dup(a, a, 2); return a[1]; }
