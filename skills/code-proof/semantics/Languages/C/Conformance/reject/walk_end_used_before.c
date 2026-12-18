// expect-reject: does not compile: variable 'end' is uninitialized when used here
// An end pointer compared before its one assignment (clang -Wuninitialized,
// a frontend flag; `check_assigned` would reject it too).
static int s(const int *p, int n) {
  const int *end;
  int r = p < end;
  end = p + n;
  return r + (p < end);
}
int f(int i) { int a[2] = {i, 2}; return s(a, 2); }
