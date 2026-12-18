// expect-reject: read of x, which may be uninitialised
int f(int n) {
  int x;
  if (n) x = 1;
  return n ? x : 0;
}
