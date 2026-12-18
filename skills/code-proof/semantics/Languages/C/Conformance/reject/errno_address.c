// expect-reject: address of a global variable (errno
// A pointer to errno passed as an out-parameter.
#include <errno.h>
static void set(int *p) { *p = 1; }
int f(void) { set(&errno); return errno; }
