// expect-reject: compound assignment inside an expression in a loop condition, a conditional operand
int f(int a, int b) {
  int x = 0;
  if (a > 0 && (x += b) > 1) return x;
  return 0;
}
