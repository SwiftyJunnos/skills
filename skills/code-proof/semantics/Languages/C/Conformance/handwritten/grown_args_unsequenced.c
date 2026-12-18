// Formerly a rejection program, now admitted (README "Pure calls", FnCtx.e_incdec).
int g(int x) {
  return x;
}
int h(int x, int y) {
  return x + y;
}
int f(int a) {
  return h(g(a), g(a));
}
// lhl-case: f [5]
// lhl-case: f [-3]
