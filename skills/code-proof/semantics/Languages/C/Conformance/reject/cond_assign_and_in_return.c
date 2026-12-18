// expect-reject: assignment inside an expression
// && in a return, not a controlling expression.
int f(int a, int b) {
  int x = 0;
  return a > 0 && (x = b) > 0 && x < 9;
}
