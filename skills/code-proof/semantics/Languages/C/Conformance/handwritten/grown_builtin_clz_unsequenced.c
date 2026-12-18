// Formerly a rejection program, now admitted (README "Pure calls", FnCtx.e_incdec).
int g(unsigned x) { return (int)x; }
int f(unsigned x) {
  return __builtin_clz(x) + g(x);
}
// lhl-case: f [1]
// lhl-case: f [0]
// lhl-case: f [4294967295]
