// expect-reject: the same object passed twice
// Two walked out-pointers into one array.
static void two(int *s, int *d) { s[0] = 1; d[1] = 2; }
int f(int i) { int a[2] = {i, 2}; two(a, &a[0]); return a[0]; }
