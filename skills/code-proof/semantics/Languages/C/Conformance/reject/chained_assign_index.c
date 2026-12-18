// expect-reject: chained assignment through an index
int f(int i) {
  int a[4] = { 0, 0, 0, 0 };
  int b;
  a[i & 3] = b = 5;
  return a[0] + b;
}
