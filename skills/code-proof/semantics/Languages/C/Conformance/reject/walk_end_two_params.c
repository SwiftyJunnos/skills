// expect-reject: comparison or difference of pointers into different arrays
// Two end pointers of two buffers subtracted.
static long s(const int *p, const int *q, int n) {
  const int *e1 = p + n;
  const int *e2 = q + n;
  return p[0] + q[0] + (e1 - e2);
}
int f(int i) { int a[2] = {i, 2}; int b[2] = {i, 3}; return (int)s(a, b, 2); }
