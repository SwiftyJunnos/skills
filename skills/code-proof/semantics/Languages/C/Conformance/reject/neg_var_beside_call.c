// expect-reject: unsequenced call and operation that may fail
// `-y` may overflow (y = INT_MIN): its order against the call matters.
#include <stdlib.h>
static int must_pos(int x) { if (x < 0) abort(); return x; }
int f(int x, int y) { return -y - must_pos(x); }
