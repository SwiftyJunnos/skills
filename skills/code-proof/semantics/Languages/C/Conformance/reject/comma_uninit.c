// expect-reject: read of x, which may be uninitialised
int f(int n) {
  int x, y;
  if (n) x = 1;
  y = 0, y = n ? x : 0;
  return y;
}
