// expect-reject: does not compile
int f(int a) {
  int x[2] = {a, a};
  int y[2] = {0};
  y = x;
  return y[0];
}
