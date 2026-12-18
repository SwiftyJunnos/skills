// Formerly a rejection program, now admitted (README "Pure calls", FnCtx.e_incdec).
// Only the negation of a constant is folded, not of an operation on one.
static int g(int x) { return x; }
int f(int x) { return -(2 * 3) - g(x); }
// lhl-case: f [5]
// lhl-case: f [-2147483643]
// lhl-case: f [-2147483642]
