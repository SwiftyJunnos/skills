// expect-reject: unsequenced call
static int sq(int a) { int r = 0; while (a > 0) { r += 2; a--; } return r; }
static int wrap(int a) { return sq(a) + 1; }
static int dbl(int a) { return a * 2; }
int f(int a) { return wrap(a) + dbl(a); }
