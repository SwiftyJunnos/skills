// expect-reject: end pointer end assigned more than once
// An end pointer declared without an initializer and assigned twice.
static int s(const int *p, int n) {
  const int *end;
  end = p + n;
  int r = p < end;
  end = p + 1;
  return r + (p < end);
}
int f(int i) { int a[2] = {i, 2}; return s(a, 2); }
