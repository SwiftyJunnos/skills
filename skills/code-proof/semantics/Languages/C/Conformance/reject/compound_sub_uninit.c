// expect-reject: read of x, which may be uninitialised
int f(int a) {
  int x;
  if (a) x = 1;
  int r = a ? 0 : (x += a);
  return r;
}
