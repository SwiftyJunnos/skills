// Formerly a rejection program, now admitted (README "Pure calls", FnCtx.e_incdec).
int g(int x) {
  return x;
}
int f(int i) {
  int v[2] = {0};
  v[i] = g(i);
  return v[0];
}
// lhl-case: f [0]
// lhl-case: f [1]
// lhl-case: f [2]
