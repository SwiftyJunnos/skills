// expect-reject: does not compile: initializer element is not a compile-time constant
// errno in a file-scope initializer (not a constant expression).
#include <errno.h>
static int g = errno;
int f(void) { return g; }
