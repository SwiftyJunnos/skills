// expect-reject: through a walked pointer
// A walked pointer as the result of an overflow builtin.
static int add_to(int *p, int a, int b) { p[1] = 0; return __builtin_add_overflow(a, b, p); }
int f(int a, int b) { int r[2] = {0, 0}; int o = add_to(r, a, b); return o + r[0]; }
