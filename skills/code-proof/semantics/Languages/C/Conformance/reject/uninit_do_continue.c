// expect-reject: read of x, which may be uninitialised
int f(int n) {
  int x;
  do {
    if (n) continue;
    x = 1;
  } while (x > 2);
  return 0;
}
