// expect-reject: unsequenced call
static int g = 0;
static int bump(int a) { g = g + a; return g; }
static int dbl(int a) { return a * 2; }
int f(int a) { return bump(a) + dbl(a); }
