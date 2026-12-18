// expect-reject: an out-argument's object named elsewhere in the statement
// r is written by the builtin and read unsequenced with it.
int f(int a) {
  int r = 0;
  return __builtin_add_overflow(a, 1, &r) + r;
}
