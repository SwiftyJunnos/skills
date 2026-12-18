// expect-reject: end pointer end used other than in a comparison or difference
static int back(const int *p, int n) {
  const int *end = p + n;
  int s = 0;
  while (p < end) { end--; s += p[0]; }
  return s;
}
int f(int i) { int a[2] = {i, 2}; return back(a, 2); }
