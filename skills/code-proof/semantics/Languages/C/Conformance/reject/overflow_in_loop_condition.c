// expect-reject: in a loop condition or a conditional operand
int f(int a) {
  int r = a;
  while (!__builtin_mul_overflow(r, 2, &r)) {}
  return r;
}
