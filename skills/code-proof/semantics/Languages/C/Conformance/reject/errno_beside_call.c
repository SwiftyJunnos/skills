// expect-reject: an out-argument's object named elsewhere in the statement
// errno read beside a call that sets it: unsequenced (the order of the
// read and the call's write is unspecified).
#include <errno.h>
static int set(int x) { errno = x; return x; }
int f(int x) { errno = 0; return set(x) + errno; }
