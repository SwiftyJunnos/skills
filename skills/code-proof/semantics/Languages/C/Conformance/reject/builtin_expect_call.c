// expect-reject: __builtin_expect with an expected value other than an integer literal
// The expected value a call: dropping it would drop the call's effects.
static int g(int *p) { *p = 1; return 0; }
int f(int x) {
  int y = 0;
  if (__builtin_expect(x != 0, g(&y))) return y;
  return y;
}
