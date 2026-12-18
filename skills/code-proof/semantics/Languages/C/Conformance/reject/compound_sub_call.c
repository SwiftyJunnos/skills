// expect-reject: unsequenced call
int g(int a) { return a + 1; }
int f(int a, int b) {
  int r = g(a) + (b += 1);
  return r;
}
