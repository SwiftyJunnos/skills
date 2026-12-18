// expect-reject: an out-argument's object named elsewhere in the statement, or an inner assignment's
// Assigned and read unsequenced inside the right operand.
struct s { int a, b; };
int f(int a, int b) {
  struct s v = { 0, 0 };
  if (a > 0 && (v.a = b) + v.a > 1) return v.a;
  return 0;
}
