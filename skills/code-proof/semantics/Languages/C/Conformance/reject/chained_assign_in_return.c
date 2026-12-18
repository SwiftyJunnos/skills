// expect-reject: assignment inside an expression
int f(int v) {
  int a = 0, b = 0;
  return a = b = v;
}
