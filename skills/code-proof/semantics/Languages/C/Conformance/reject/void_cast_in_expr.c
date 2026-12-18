// expect-reject: does not compile
int f(int a) {
  int b = ((void)a, 1) + (void)a;
  return b;
}
