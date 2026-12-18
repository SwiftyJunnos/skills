// expect-reject: assignment inside an expression
int f(int a) {
  int b = 0;
  int c = (b = a, b + 1);
  return c;
}
