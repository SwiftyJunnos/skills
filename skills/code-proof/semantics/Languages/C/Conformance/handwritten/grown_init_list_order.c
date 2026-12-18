// Formerly a rejection program, now admitted (README "Pure calls", FnCtx.e_incdec).
struct p { int x; int y; };
int g(int x) {
  return 10 / x;
}
int f(int a) {
  struct p q = {g(a), 100 / a};
  return q.x;
}
// lhl-case: f [5]
// lhl-case: f [0]
// lhl-case: f [-7]
