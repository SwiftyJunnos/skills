// expect-reject: unsequenced call
#include <stdlib.h>
static int chk(int a) { if (a < 0) { abort(); } return a; }
static int dbl(int a) { return a * 2; }
int f(int a) { return chk(a) + dbl(a); }
