// expect-reject: read of y, which may be uninitialised
int f(int x) {
  int y;
  switch (x) { case 0: y = 1; break; case 1: y = 2; break; }
  return y;
}
