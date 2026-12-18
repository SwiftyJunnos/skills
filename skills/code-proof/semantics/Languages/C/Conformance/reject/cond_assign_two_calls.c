// expect-reject: unsequenced call
static int g(int y) { return y; }
int f(int a) {
  int x = 0;
  if ((x = g(a)) + g(a) > 0) return x;
  return 0;
}
