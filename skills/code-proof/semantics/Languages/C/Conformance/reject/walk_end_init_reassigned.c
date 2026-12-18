// expect-reject: end pointer end used other than in a comparison or difference
// An end pointer initialised at its declaration and assigned again.
static int s(const int *p, int n) {
  const int *end = p + n;
  int r = p < end;
  end = p + 1;
  return r + (p < end);
}
int f(int i) { int a[2] = {i, 2}; return s(a, 2); }
