// expect-reject: compound assignment inside an expression in a loop condition, a conditional operand
int f(int a, int b) {
  int r = a > 0 && (b += 1) > 2;
  return r + b;
}
