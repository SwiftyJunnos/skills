// expect-reject: end pointer end assigned other than as a statement of the function's outermost block
// An end pointer assigned in a loop body.
static int s(const int *p, int n) {
  const int *end;
  int r = 0;
  for (int i = 0; i < 2; i++) { end = p + n; r += p < end; }
  return r;
}
int f(int i) { int a[2] = {i, 2}; return s(a, 2); }
