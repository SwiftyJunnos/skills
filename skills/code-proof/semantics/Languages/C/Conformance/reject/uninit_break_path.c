// expect-reject: read of x, which may be uninitialised
int f(int n) {
  int x;
  while (1) {
    if (n > 5) break;
    x = n;
    n++;
  }
  return x;
}
