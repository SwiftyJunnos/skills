// expect-reject: read of x, which may be uninitialised
int f(int n) {
  int x;
  for (int i = 0; i < n; i = x) {
    if (i) continue;
    x = i + 1;
  }
  return 0;
}
