// expect-reject: expression statement without effect
int f(int a) {
  (long)a;
  return a;
}
