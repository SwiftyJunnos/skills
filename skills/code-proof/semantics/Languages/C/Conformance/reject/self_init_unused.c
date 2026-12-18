// expect-reject: used in its own initializer
int f(int a) {
  int x = (x = 1) + a;
  return a;
}
