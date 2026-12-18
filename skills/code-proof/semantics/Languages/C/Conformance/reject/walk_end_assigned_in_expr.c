// expect-reject: end pointer end assigned other than as a statement of the function's outermost block
// An end pointer assigned inside a controlling expression.
static int s(const int *p, int n) {
  const int *end;
  if ((end = p + n) > p) return p < end;
  return 0;
}
int f(int i) { int a[2] = {i, 2}; return s(a, 2); }
