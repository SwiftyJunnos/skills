// expect-reject: unless the callee guards it
#include <stddef.h>
static int set(int *p) { *p = 1; return 0; }
int f(int a) { return set(NULL) + a; }
