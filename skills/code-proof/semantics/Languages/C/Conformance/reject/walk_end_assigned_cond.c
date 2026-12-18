// expect-reject: end pointer end assigned other than as a statement of the function's outermost block
// An end pointer assigned on one path only.
static int s(const int *p, int n) {
  const int *end;
  if (n > 0) end = p + n;
  return n > 0 && p < end;
}
int f(int i) { int a[2] = {i, 2}; return s(a, 2); }
