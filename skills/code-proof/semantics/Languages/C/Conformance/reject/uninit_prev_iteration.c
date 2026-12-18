// expect-reject: read of x, which may be uninitialised
int f(int n) {
  int x;
  int r = 0;
  for (int i = 0; i < n; i++) {
    if (i) r += x;
    x = i;
  }
  return r;
}
