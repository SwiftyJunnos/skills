// expect-reject: enum in a block
int f(int a) {
  enum local { ONE = 1 };
  return a + ONE;
}
