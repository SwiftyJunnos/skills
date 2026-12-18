// expect-reject: storage class static
int f(int a) {
  static int s = 0;
  return a + s;
}
