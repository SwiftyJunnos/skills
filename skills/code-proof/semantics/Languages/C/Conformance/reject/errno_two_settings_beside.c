// expect-reject: unsequenced calls
// Two calls setting errno in one expression: their order decides errno.
#include <errno.h>
static int set(int x) { errno = x; return 0; }
int f(int x) { int r = set(x) + set(x + 1); return r + errno; }
