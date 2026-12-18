// expect-reject: in a loop condition or a conditional operand
int f(int a, int b) {
  int r = 0;
  if (a > 0 && __builtin_add_overflow(a, b, &r)) return -1;
  return r;
}
