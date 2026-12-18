// expect-reject: unsequenced call and operation that may fail
static int g(int y) { return y; }
int f(int i) {
  int a[2] = { 0, 0 };
  if ((a[i] = g(i)) > 0) return a[0];
  return 0;
}
