// expect-reject: comparison or difference of pointers into different arrays
// An end pointer of one buffer compared with another buffer's pointer.
static int cmp(const int *p, const int *q, int n) {
  const int *end = p + n;
  return q[0] + (q < end);
}
int f(int i) { int a[2] = {i, 2}; int b[2] = {i, 3}; return cmp(a, b, 2); }
