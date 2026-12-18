// expect-reject: expression statement without effect or outside the slice (ConditionalOperator
int f(int a) {
  a ? (void)0 : (void)a;
  return a;
}
