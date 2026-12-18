// expect-reject: unsequenced
static int put(int a, int *p) { *p = a; return a; }
static int dbl(int a) { return a * 2; }
int f(int a) { int t = 0; return put(a, &t) + dbl(a); }
