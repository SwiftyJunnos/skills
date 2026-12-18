// expect-reject: read of x, which may be uninitialised
int f(int n) {
  int x;
  while (n > 0) {
    x = n;
    n--;
  }
  return x;
}
