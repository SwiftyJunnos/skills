// expect-reject: does not compile: variable 'end' is uninitialized when used here
// An end pointer compared in a loop before its one assignment.
static int s(const int *p, int n) {
  const int *end;
  int r = 0;
  while (r < n) { r++; if (r > 1 && p < end) return r; }
  end = p + n;
  return p < end;
}
int f(int i) { int a[2] = {i, 2}; return s(a, 2); }
