// Formerly a rejection program, now admitted (README "Pure calls", FnCtx.e_incdec).
int f(int a) {
  int b = a++;
  return b;
}
// lhl-case: f [5]
// lhl-case: f [2147483647]
