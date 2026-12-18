// expect-reject: pointer arithmetic
// A comparison of p + k with p itself, without an end pointer: not in the
// slice (only comparisons with an end pointer).
static int s(const int *p, int n) {
  return p[0] + (p + n > p);
}
int f(int i) { int a[2] = {i, 2}; return s(a, 2); }
