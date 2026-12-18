// expect-reject: end pointer end used other than in a comparison or difference
static int last(const int *p, int n) {
  const int *end = p + n;
  return end[-1];
}
int f(int i) { int a[2] = {i, 2}; return last(a, 2); }
