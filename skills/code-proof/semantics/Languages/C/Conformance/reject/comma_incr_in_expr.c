// expect-reject: ++ or -- inside an expression
int f(int a) {
  int n = 0;
  while ((n++, n < a)) {
  }
  return n;
}
