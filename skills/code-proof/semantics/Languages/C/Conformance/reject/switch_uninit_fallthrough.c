// expect-reject: read of y, which may be uninitialised
int f(int x) {
  int y;
  for (int i = 0; i < 2; i++) {
    switch (x + i) { case 0: y = 1; break; case 1: x = y; break; default: y = 3; }
  }
  return x;
}
