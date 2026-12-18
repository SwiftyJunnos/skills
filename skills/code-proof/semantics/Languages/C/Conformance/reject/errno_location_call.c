// expect-reject: pointer dereference of other than a pointer parameter
// glibc's function called directly, not through the errno macro.
#include <errno.h>
int f(void) { return *__errno_location(); }
