// expect-reject: unsequenced call
static int sq(int a) { int r = 0; for (int i = 0; i < a; i++) { r += a; } return r; }
static int dbl(int a) { return a * 2; }
int f(int a) { return sq(a) + dbl(a); }
