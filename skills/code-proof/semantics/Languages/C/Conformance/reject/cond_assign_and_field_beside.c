// expect-reject: an out-argument's object named elsewhere in the statement, or an inner assignment's
// The field assigned in the && operand is read beside the && (unsequenced:
// undefined, C17 6.5p2); clang's -Wunsequenced does not see fields.
struct s { int a, b; };
int f(int a, int b) {
  struct s v = { 0, 0 };
  if (((v.a = a) > 0 && b > 0) + v.a > 1) return v.a;
  return 0;
}
