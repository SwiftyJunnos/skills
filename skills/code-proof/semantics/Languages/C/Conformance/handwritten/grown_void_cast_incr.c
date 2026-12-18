// Formerly a rejection program, now admitted (README "Pure calls", FnCtx.e_incdec).
int f(int a) {
  (void)a++;
  return a;
}
// lhl-case: f [5]
// lhl-case: f [2147483647]
