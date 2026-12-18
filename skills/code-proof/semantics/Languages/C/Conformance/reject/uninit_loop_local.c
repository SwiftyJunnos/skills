// expect-reject: read of x, which may be uninitialised
int f(int n) {
  int r = 0;
  for (int i = 0; i < n; i++) {
    int x;
    if (i == 0) x = 5;
    if (i) r += x;
  }
  return r;
}
