// Formerly a rejection program, now admitted (README "Pure calls", FnCtx.e_incdec).
int g(int a) { return a + 1; }
int f(int a) {
  return (g(a), 1) + g(a);
}
// lhl-case: f [5]
// lhl-case: f [2147483647]
