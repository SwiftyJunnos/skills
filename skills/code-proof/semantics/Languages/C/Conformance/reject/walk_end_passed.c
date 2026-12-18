// expect-reject: end pointer end used other than in a comparison or difference
static int first(const int *q) { return q[0]; }
static int s(const int *p, int n) {
  const int *end = p + n;
  return first(end);
}
int f(int i) { int a[2] = {i, 2}; return s(a, 1); }
