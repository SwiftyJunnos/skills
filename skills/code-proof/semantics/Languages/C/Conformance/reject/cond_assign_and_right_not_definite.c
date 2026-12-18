// expect-reject: read of v.b, which may be uninitialised
// The right operand's assignment runs only if the left is true: v.b is not
// definitely assigned after the if (clang's -Wsometimes-uninitialized does
// not see fields).
struct s { int a, b; };
int f(int a, int b) {
  struct s v;
  v.a = 0;
  if (a > 0 && (v.b = b) > 0) return v.a;
  return v.b;
}
