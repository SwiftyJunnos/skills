// expect-reject: expression statement without effect
int f(int a) {
  a + 1;
  return a;
}
