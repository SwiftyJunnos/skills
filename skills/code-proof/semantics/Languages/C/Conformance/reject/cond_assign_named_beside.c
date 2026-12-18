// expect-reject: an out-argument's object named elsewhere in the statement, or an inner assignment's
// Modifying s.a and reading it unsequenced is undefined (C17 6.5p2); clang's
// -Wunsequenced does not see fields.
struct s { int a, b; };
static int g(int y) { return y; }
int f(int y) {
  struct s v = { 0, 0 };
  if ((v.a = g(y)) != v.a) return 1;
  return v.a;
}
