// expect-reject: compiler builtin __builtin_assume
// A neighbouring hint with a meaning (a false operand is undefined): not
// admitted with __builtin_expect.
int f(int x) {
  __builtin_assume(x > 0);
  return x;
}
