// expect-reject: pointer arithmetic
// Pointer subtraction.
static long dist(const int *p, const int *q) { return p[0] + (q - p); }
int f(int i) { int a[2] = {i, i}; return (int)dist(a, &a[1]); }
