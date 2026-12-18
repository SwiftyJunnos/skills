// Formerly a rejection program, now admitted (README "Pure calls", FnCtx.e_incdec).
static int g(int x) { return x; }
int f(int x) { return -g(x) - g(x + 1); }
// lhl-case: f [5]
// lhl-case: f [-2147483648]
// lhl-case: f [2147483647]
