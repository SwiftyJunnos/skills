// expect-reject: a call with an out-parameter in a loop condition or a conditional operand
// The right operand of && runs conditionally: only an assignment may be
// hoisted into it, not a call with an out-parameter.
static int bump(int *s) { *s += 1; return *s; }
int f(int a) {
  int s = 0, x = 0;
  if (a > 0 && (x = bump(&s)) > 1) return x;
  return s;
}
